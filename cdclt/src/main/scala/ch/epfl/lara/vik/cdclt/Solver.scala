package ch.epfl.lara.vik.cdclt

import scala.collection.mutable.ArrayBuffer

/** A CDCL(T) solver over `numVars` variables and the clauses given to
 *  [[Solver.addClause]], with `theory` deciding the atoms.
 *
 *  Unit propagation watches two literals per clause: a clause is visited only
 *  when one of its two watched literals becomes false, and then either another
 *  non-false literal takes over the watch, or the other watched literal is
 *  true, or the clause is unit (the other watched literal is propagated) or
 *  false (a conflict). Nothing is done on backtracking. Decisions take the
 *  unassigned variable most recently involved in a conflict (variable
 *  move-to-front) and give it the value it last had (phase saving, false at
 *  first). The search restarts from level 0 after a number of conflicts
 *  following the Luby sequence (times 100), keeping the learned clauses; there
 *  is no clause deletion. After a conflict, the first unique implication point
 *  clause is learned and the solver backjumps to the level where it is unit.
 *
 *  The trail is a stack of assigned literals with, per variable, its level and
 *  reason, in the style of CreuSAT (Skotåm 2022), whose proofs rest on these
 *  invariants: every literal is on the trail at most once, levels are
 *  non-decreasing along it, the reason clause of a propagated literal is
 *  "post-unit" (the literal, at index 0, is true and the others are false; a
 *  theory reason is explained lazily into such a clause), and a learned clause
 *  is a resolvent of clauses of the database, so the database stays
 *  equisatisfiable with the input. `Unsat` means a conflict at level 0, i.e.
 *  the empty clause by resolution; `Sat` means a complete assignment without
 *  conflict, which needs no completeness argument for propagation or decisions.
 *
 *  Watched literals are the first two of each clause of two or more literals;
 *  when propagation is complete, a false watched literal implies that the other
 *  one is true (assigned at the same level or before), so that backtracking
 *  never invalidates a watch.
 */
object Solver:
  enum Result:
    case Sat(model: Array[Boolean])
    case Unsat

    /** The fuel is spent (see [[Solver.solve]]), or a theory gave up. */
    case Unknown

final class Solver(numVars: Int, theory: Theory = NoTheory, restartInterval: Int = 100, proofs: Boolean = false):
  import Solver.Result

  private val Decision = -1
  private val FromTheory = -2

  /** The variables so far: `numVars`, plus one per [[newVar]]. */
  private var varCount = numVars

  /** Value of each literal: 1 true, -1 false, 0 unassigned. */
  private var value = new Array[Byte](2 * numVars)

  /** Decision level of each assigned variable. */
  private var level = new Array[Int](numVars)

  /** Why each assigned variable has its value: the index of the clause that
   *  propagated it, `Decision`, or `FromTheory` (explained lazily).
   */
  private var reason = new Array[Int](numVars)

  /** The assigned literals in order. */
  private val trail = ArrayBuffer.empty[Lit]

  /** Length of `trail` at each decision; the decision level is its length. */
  private val trailLim = ArrayBuffer.empty[Int]

  /** Literals of `trail` before `qhead` have been propagated and asserted to
   *  the theory.
   */
  private var qhead = 0

  private val clauses = ArrayBuffer.empty[Array[Lit]]

  /** Indices of the clauses watching each literal (their literal 0 or 1). */
  private val watches = ArrayBuffer.fill(2 * numVars)(ArrayBuffer.empty[Int])

  /** A conflict at level 0 (an empty clause, or a unit contradicting another).
   */
  private var unsat = false

  /** Variable move-to-front (Biere and Fröhlich 2015): the variables in a
   *  doubly linked list, `vmtfHead` first; a variable involved in a conflict
   *  moves to the front, and decisions take the first unassigned one. Each
   *  variable carries the time it last moved, so that `vmtfSearch`, the
   *  position from which the next decision searches, can be reset when a
   *  variable before it becomes unassigned. A greater stamp must mean earlier
   *  in the list for every pair, so the initial stamps decrease along the
   *  initial list (`-v`) and the bumped ones grow from 1: without that, two
   *  never-bumped variables compare equal and the reset can leave `vmtfSearch`
   *  past an unassigned variable — a decision never made, and a `Sat` on an
   *  incomplete assignment.
   *
   *  A deferred variable ([[defer]]) keeps its place in the list and is decided
   *  only when every other variable is assigned: `vmtfFirst` is `vmtfSearch`
   *  for the others, the position from which the search for one of them starts,
   *  `-1` when it ran off the list.
   */
  private var vmtfPrev = Array.tabulate(numVars)(v => v - 1)
  private var vmtfNext = Array.tabulate(numVars)(v => if v + 1 < numVars then v + 1 else -1)
  private var vmtfStamp = Array.tabulate(numVars)(v => -v.toLong)
  private var vmtfHead = if numVars > 0 then 0 else -1
  private var vmtfTail = numVars - 1
  private var vmtfSearch = vmtfHead
  private var vmtfFirst = vmtfHead
  private var deferred = new Array[Boolean](numVars)
  private var anyDeferred = false
  private var vmtfTime = 0L

  /** The value each variable had when last unassigned (phase saving), false at
   *  first.
   */
  private var phase = new Array[Boolean](numVars)

  /** Whether the variable has been decided or assigned before: its first
   *  decision may take the theory's phase, the later ones keep the saved one (a
   *  theory phase at every decision loses phase saving's locality, measured ten
   *  times slower on an unsat bit-vector file).
   */
  private var seen = new Array[Boolean](numVars)

  /** How many variables there are: the solver adds some itself for a
   *  [[Theory.Result.Split]].
   */
  def vars: Int = varCount

  /** Adds a variable — unassigned, false phase, last in the decision order —
   *  and returns it. Solving between two [[newVar]]s is fine: the arrays grow,
   *  the trail is untouched. The solver adds variables itself for a
   *  [[Theory.Result.Split]].
   */
  def newVar(): Var =
    val v = varCount
    varCount += 1
    if 2 * varCount > value.length then
      val n = math.max(4, 2 * value.length)
      value = java.util.Arrays.copyOf(value, n)
      level = java.util.Arrays.copyOf(level, n / 2)
      reason = java.util.Arrays.copyOf(reason, n / 2)
      phase = java.util.Arrays.copyOf(phase, n / 2)
      seen = java.util.Arrays.copyOf(seen, n / 2)
      vmtfPrev = java.util.Arrays.copyOf(vmtfPrev, n / 2)
      vmtfNext = java.util.Arrays.copyOf(vmtfNext, n / 2)
      vmtfStamp = java.util.Arrays.copyOf(vmtfStamp, n / 2)
      deferred = java.util.Arrays.copyOf(deferred, n / 2)
      if proof != null then
        reasonStep = java.util.Arrays.copyOf(reasonStep, n / 2)
        unitStep = java.util.Arrays.copyOf(unitStep, n / 2)
        java.util.Arrays.fill(reasonStep, v, n / 2, -1)
        java.util.Arrays.fill(unitStep, v, n / 2, -1)
    watches += ArrayBuffer.empty
    watches += ArrayBuffer.empty
    vmtfPrev(v) = vmtfTail
    vmtfNext(v) = -1
    vmtfStamp(v) = -v.toLong // last in the order: the smallest stamp so far
    if vmtfTail >= 0 then vmtfNext(vmtfTail) = v else vmtfHead = v
    vmtfTail = v
    if vmtfSearch < 0 then vmtfSearch = v
    if vmtfFirst < 0 then vmtfFirst = v
    v

  /** Conflicts so far, and the count at which to restart next (Luby sequence
   *  times 100).
   */
  private var conflicts = 0L
  private var decisions = 0L
  private var restarts = 0

  /** Statistics of the search so far. */
  def numConflicts: Long = conflicts
  def numDecisions: Long = decisions

  /** Literals assigned, and clauses visited by Boolean propagation (a watcher,
   *  or a literal scanned for a new watch): the work between two decisions,
   *  which a fuel counts besides them (see `ch.epfl.lara.vik.Solver.spent`).
   */
  def numPropagations: Long = propagations
  def numClauseVisits: Long = clauseVisits
  private var propagations = 0L
  private var clauseVisits = 0L
  private var nextRestart = restartInterval.toLong

  /** The `i`-th term (from 0) of the Luby sequence 1, 1, 2, 1, 1, 2, 4, 1, 1,
   *  2, 1, 1, 2, 4, 8, ...
   */
  private def luby(i: Int): Long =
    var size = 1
    var seq = 0
    while size < i + 1 do
      seq += 1
      size = 2 * size + 1
    var x = i
    while size - 1 != x do
      size = (size - 1) >> 1
      seq -= 1
      x = x % size
    1L << seq

  def decisionLevel: Int = trailLim.length

  /** Unwinds the search to level 0, the theories included: called between
   *  solves, so that what is added next lands in the persistent state, never on
   *  the trail.
   */
  def unwind(): Unit = backtrack(0)

  /** Adds a clause; only before the search. */
  def addClause(lits: Lit*): Unit = addClause(lits.toArray)

  def addClause(lits: Array[Lit]): Unit = addClause(lits, null)

  /** Adds a clause, with what it stands for in the proof (see
   *  [[Proof.Step.Input]]).
   */
  def addClause(lits: Array[Lit], origin: AnyRef | Null): Unit =
    backtrack(0) // a clause added between two solves leaves the previous model
    val c = distinct(lits)
    if tautology(c) then return
    val p = proof
    if p != null then stepOf.put(c, p.add(Proof.Step.Input(c.clone(), origin)))
    // Literals false at level 0 are false for good: move the others first, and treat the clause accordingly.
    val alive = c.count(l => value(l.index) >= 0)
    if alive == 0 then
      if p != null && !unsat then p.conclusion = refute(c)
      unsat = true
      return
    var i = 0
    var j = 0
    while j < alive do
      if value(c(i).index) >= 0 then
        val l = c(i)
        c(i) = c(j)
        c(j) = l
        j += 1
      i += 1
    val index = clauses.length
    clauses += c
    if alive == 1 && value(c(0).index) == 0 then enqueue(c(0), index)
    if c.length >= 2 then
      watches(c(0).index) += index
      watches(c(1).index) += index

  /** The literals of a clause without the repeated ones, in the order of their
   *  first occurrences, in an array of its own. Clauses are short, and every
   *  one the encoder makes comes through here: compared as the integers they
   *  are, where a set would box each of them.
   */
  private def distinct(lits: Array[Lit]): Array[Lit] =
    if lits.length > 32 then lits.distinct
    else
      val out = new Array[Int](lits.length)
      var n = 0
      var i = 0
      while i < lits.length do
        val l = lits(i).index
        var j = 0
        while j < n && out(j) != l do j += 1
        if j == n then
          out(n) = l
          n += 1
        i += 1
      val kept = new Array[Lit](n)
      i = 0
      while i < n do
        kept(i) = Lit.fromIndex(out(i))
        i += 1
      kept

  /** Whether a clause holds a literal and its negation. */
  private def tautology(c: Array[Lit]): Boolean =
    if c.length > 32 then c.exists(l => c.contains(l.neg))
    else
      var i = 0
      while i < c.length do
        val n = c(i).neg.index
        var j = i + 1
        while j < c.length do
          if c(j).index == n then return true
          j += 1
        i += 1
      false

  private def enqueue(lit: Lit, why: Int): Unit =
    propagations += 1
    value(lit.index) = 1
    value(lit.neg.index) = -1
    level(lit.variable) = decisionLevel
    reason(lit.variable) = why
    trail += lit

  /** Boolean and theory propagation to a fixpoint. Returns a false clause when
   *  there is a conflict, `null` otherwise.
   */
  private def propagate(): Array[Lit] | Null =
    while true do
      while qhead < trail.length do
        val p = trail(qhead)
        qhead += 1
        theory.assertLit(p)
        val conflict = visitWatchers(p.neg)
        if conflict != null then return conflict
      theory.propagate() match
        case Theory.Result.Conflict(reasons) => return lemma(reasons.map(_.neg).toArray)
        case Theory.Result.Unknown =>
          gaveUp = true
          return null
        case Theory.Result.Split(_) => throw IllegalStateException("a split outside the final check")
        case Theory.Result.Ok(implied) =>
          var progress = false
          var i = 0
          while i < implied.length do
            val l = implied(i)
            if value(l.index) == 0 then
              enqueue(l, FromTheory)
              progress = true
            else if value(l.index) < 0 then return lemma(theoryClause(l)) // implied, yet false: a conflict
            i += 1
          if !progress then return null
    null

  /** Visits the clauses watching `falseLit`, which just became false: each one
   *  either moves that watch to a non-false literal, is satisfied by its other
   *  watched literal, propagates it (unit), or is a conflict. Returns the
   *  conflicting clause, `null` if none.
   */
  private def visitWatchers(falseLit: Lit): Array[Lit] | Null =
    val ws = watches(falseLit.index)
    var i = 0
    var j = 0 // watchers kept so far
    var conflict: Array[Lit] | Null = null
    while i < ws.length && conflict == null do
      val index = ws(i)
      i += 1
      clauseVisits += 1
      val c = clauses(index)
      if c(0) == falseLit then // the false watched literal goes to index 1
        c(0) = c(1)
        c(1) = falseLit
      val other = c(0)
      if value(other.index) > 0 then
        ws(j) = index
        j += 1
      else
        var k = 2
        while k < c.length && value(c(k).index) < 0 do k += 1
        clauseVisits += k - 2
        if k < c.length then // watch that literal instead
          c(1) = c(k)
          c(k) = falseLit
          watches(c(1).index) += index
        else
          ws(j) = index
          j += 1
          if value(other.index) < 0 then conflict = c else enqueue(other, index)
    while i < ws.length do // after a conflict, keep the remaining watchers
      ws(j) = ws(i)
      i += 1
      j += 1
    ws.takeInPlace(j)
    conflict

  /** The clause of the theory's explanation of `lit`: `lit`, then the negations
   *  of the literals that imply it. A reason clause when `lit` is assigned by
   *  the theory, a conflict clause when the theory implies `lit` while it is
   *  false.
   */
  private def theoryClause(lit: Lit): Array[Lit] = (lit +: theory.explain(lit).map(_.neg)).toArray

  /** The clause explaining the assignment of `lit`: `lit` at index 0, then the
   *  negations of the literals that implied it, which are all false. A theory
   *  reason is asked again of the theory unless `cached` and the proof has one:
   *  conflict analysis asks again, as it does without a proof, since the
   *  explanation may change with the theory's state and the search follows it.
   *  A new explanation is a new lemma.
   */
  private def reasonClause(lit: Lit, cached: Boolean = false): Array[Lit] =
    val why = reason(lit.variable)
    if why != FromTheory then clauses(why)
    else
      val p = proof
      if p == null then theoryClause(lit)
      else
        val step = reasonStep(lit.variable)
        if cached && step >= 0 then p.steps(step).clause
        else
          val clause = theoryClause(lit)
          if step >= 0 && p.steps(step).clause.sameElements(clause) then p.steps(step).clause
          else
            reasonStep(lit.variable) = p.add(Proof.Step.Lemma(clause.clone(), theory.certificate()))
            clause

  /** The proof, when the solver was asked for one (`proofs`): the clauses, the
   *  theory lemmas and the derivations so far, and the conclusion of the last
   *  `Unsat`.
   */
  val proof: Proof | Null = if proofs then Proof() else null

  /** For the proof: the step of each clause of the database and of each theory
   *  lemma met (by identity), the step of the theory lemma explaining each
   *  variable assigned by the theory (while it is), and the step of the unit
   *  clause of each variable assigned at level 0 (once derived).
   */
  private val stepOf = java.util.IdentityHashMap[Array[Lit], Integer]()
  private var reasonStep = if proofs then Array.fill(numVars)(-1) else new Array[Int](0)
  private var unitStep = if proofs then Array.fill(numVars)(-1) else new Array[Int](0)

  /** A clause of the theory, a conflict, recorded as a lemma of the proof. */
  private def lemma(clause: Array[Lit]): Array[Lit] =
    val p = proof
    if p != null then stepOf.put(clause, p.add(Proof.Step.Lemma(clause.clone(), theory.certificate())))
    clause

  /** The step of the reason of the assigned `v`, once [[reasonClause]] has
   *  given it.
   */
  private def reasonId(v: Var): Int =
    if reason(v) == FromTheory then reasonStep(v) else stepOf.get(clauses(reason(v))).nn.intValue

  /** The steps of the unit clauses of the level-0 variables `vars`, derived
   *  (with those they need, in trail order) where not done yet.
   */
  private def units(vars: Iterable[Var]): Iterable[Int] =
    val p = proof.nn
    val needed = scala.collection.mutable.HashSet.empty[Var]
    val todo = ArrayBuffer.from(vars)
    while todo.nonEmpty do
      val v = todo.remove(todo.length - 1)
      if unitStep(v) < 0 && needed.add(v) then
        for l <- reasonClause(Lit(v, value(Lit(v).index) > 0), true) if l.variable != v do todo += l.variable
    // In trail order: a unit's reason only has variables assigned before it.
    if needed.nonEmpty then
      for lit <- trail.iterator.takeWhile(l => level(l.variable) == 0) if needed(lit.variable) do
        val v = lit.variable
        val hints = ArrayBuffer.empty[Int]
        for l <- reasonClause(lit, true) if l.variable != v do hints += unitStep(l.variable)
        hints += reasonId(v)
        unitStep(v) = p.add(Proof.Step.Derived(Array(lit), hints.distinct.toArray))
    vars.map(unitStep(_))

  /** The derivation of the empty clause from `clause`, whose literals are all
   *  false at level 0.
   */
  private def refute(clause: Array[Lit]): Int =
    val hints = units(clause.map(_.variable).distinct).toArray :+ stepOf.get(clause).nn.intValue
    proof.nn.add(Proof.Step.Derived(Array.empty, hints))

  /** The hints of the clause the last [[analyze]] learned. */
  private var learnedHints = Array.empty[Int]

  /** Conflict analysis: from a false clause, the first unique implication point
   *  clause (its first literal is the one of the current level) and the level
   *  to backjump to.
   */
  private def analyze(conflict: Array[Lit]): (Array[Lit], Int) =
    val seen = new Array[Boolean](varCount)
    val learned = ArrayBuffer[Lit](Lit(0)) // slot for the literal of the current level
    var counter = 0 // seen variables of the current level not yet resolved away
    var clause = conflict
    var first = 0 // literals of `clause` to resolve in: all of the conflict clause, then all but the implied one
    var p: Lit = Lit(0) // the literal resolved on (set before use)
    var index = trail.length - 1
    val logging = proof != null
    val resolved = if logging then ArrayBuffer(stepOf.get(conflict).nn.intValue) else null // last first
    val zeros = if logging then scala.collection.mutable.HashSet.empty[Var] else null // level-0 variables met
    while
      for i <- first until clause.length do
        val q = clause(i)
        val v = q.variable
        if logging && level(v) == 0 then zeros.nn += v
        if !seen(v) && level(v) > 0 then
          seen(v) = true
          if level(v) == decisionLevel then counter += 1 else learned += q
      // The most recently assigned seen literal of the current level.
      while !seen(trail(index).variable) do index -= 1
      p = trail(index)
      index -= 1
      seen(p.variable) = false
      bump(p.variable)
      counter -= 1
      counter > 0
    do
      clause = reasonClause(p)
      if logging then resolved.nn += reasonId(p.variable)
      first = 1
    learned(0) = p.neg
    if logging then learnedHints = (units(zeros.nn).toArray ++ resolved.nn.reverseIterator).distinct
    for l <- learned.drop(1) do bump(l.variable)
    val backjump = if learned.length == 1 then 0 else learned.tail.map(l => level(l.variable)).max
    (learned.toArray, backjump)

  private def backtrack(to: Int): Unit =
    while decisionLevel > to do
      val start = trailLim.remove(trailLim.length - 1)
      while trail.length > start do
        val lit = trail.remove(trail.length - 1)
        value(lit.index) = 0
        value(lit.neg.index) = 0
        phase(lit.variable) = lit.positive
        val v = lit.variable
        if proof != null then reasonStep(v) = -1
        if vmtfSearch < 0 || vmtfStamp(v) > vmtfStamp(vmtfSearch) then vmtfSearch = v
        if !deferred(v) && (vmtfFirst < 0 || vmtfStamp(v) > vmtfStamp(vmtfFirst)) then vmtfFirst = v
      theory.pop()
    qhead = math.min(qhead, trail.length) // a literal enqueued at a surviving level stays to be propagated

  /** Moves `v` to the front of the move-to-front list. */
  private def bump(v: Var): Unit =
    if v != vmtfHead then
      // Unlink.
      val prev = vmtfPrev(v)
      val next = vmtfNext(v)
      vmtfNext(prev) = next
      if next >= 0 then vmtfPrev(next) = prev else vmtfTail = prev
      // Link in front.
      vmtfPrev(v) = -1
      vmtfNext(v) = vmtfHead
      vmtfPrev(vmtfHead) = v
      vmtfHead = v
    vmtfTime += 1
    vmtfStamp(v) = vmtfTime
    if value(Lit(v).index) == 0 then
      vmtfSearch = v
      if !deferred(v) then vmtfFirst = v

  /** Has `v` decided only when every variable that is not deferred is assigned:
   *  for the variables whose value follows from the others', where a guess made
   *  first is a guess the others then refute one at a time.
   */
  def defer(v: Var): Unit =
    deferred(v) = true
    anyDeferred = true

  /** The first unassigned variable of the move-to-front list that is not
   *  deferred, else the first unassigned one, `-1` if none.
   */
  private def nextDecision(): Var =
    while vmtfSearch >= 0 && value(Lit(vmtfSearch).index) != 0 do vmtfSearch = vmtfNext(vmtfSearch)
    if !anyDeferred then vmtfSearch
    else
      while vmtfFirst >= 0 && (deferred(vmtfFirst) || value(Lit(vmtfFirst).index) != 0) do
        vmtfFirst = vmtfNext(vmtfFirst)
      if vmtfFirst >= 0 then vmtfFirst else vmtfSearch

  private def decide(v: Var): Unit =
    decisions += 1
    trailLim += trail.length
    theory.push()
    val value = if seen(v) then phase(v) else theory.phase(v).getOrElse(phase(v))
    seen(v) = true
    enqueue(Lit(v, value), Decision)

  /** Learns the clause of a conflict and backjumps, or reports level 0. Returns
   *  whether the search can go on. A theory conflict may involve no literal of
   *  the current level (a final check can find one after unrelated decisions):
   *  the search first backtracks to the level of its most recent literal, where
   *  the conflict already held; an empty one holds at level 0.
   */
  private def resolve(conflict: Array[Lit]): Boolean =
    val pf = proof
    if conflict.isEmpty then
      if pf != null then pf.conclusion = stepOf.get(conflict).nn.intValue
      unsat = true // a theory found the clauses inconsistent by themselves
      return false
    val top = conflict.map(l => level(l.variable)).max
    if top < decisionLevel then backtrack(top)
    if decisionLevel == 0 then
      // Every literal of the conflict is a level-0 fact: the clauses alone are unsatisfiable, for good.
      // Said here, or the next solve, starting past the literals already propagated, never meets the
      // clause again and answers sat (issue 37).
      if pf != null then pf.conclusion = refute(conflict)
      unsat = true
      false
    else
      conflicts += 1
      val (learned, to) = analyze(conflict)
      backtrack(to)
      val index = clauses.length
      clauses += learned
      if pf != null then stepOf.put(learned, pf.add(Proof.Step.Derived(learned.clone(), learnedHints)))
      if learned.length >= 2 then
        // Watch the asserting literal and a literal of the backjump level, the last to become unassigned.
        var k = 2
        while k < learned.length do
          if level(learned(k).variable) > level(learned(1).variable) then
            val l = learned(1)
            learned(1) = learned(k)
            learned(k) = l
          k += 1
        watches(learned(0).index) += index
        watches(learned(1).index) += index
      enqueue(learned(0), index) // unit at the backjump level
      if conflicts >= nextRestart then
        restarts += 1
        nextRestart = conflicts + luby(restarts) * restartInterval
        backtrack(0)
      true

  /** A theory gave up in `propagate`: the search stops. */
  private var gaveUp = false

  /** The assumptions of the last [[solve]] that made it `Unsat`: the ones in
   *  the implication cone of the first assumption found false — re-solving with
   *  just these stays `Unsat`. Empty when the clauses alone are `Unsat`, with
   *  or without the assumptions.
   */
  def unsatCore: Array[Lit] = lastCore

  private var lastCore: Array[Lit] = Array.empty

  /** MiniSat's analyzeFinal: `failed` is false under the assumptions before it,
   *  so the assumptions among the reasons of its negation, transitively, are a
   *  core.
   */
  private def analyzeCore(failed: Lit): Array[Lit] =
    val seen = new Array[Boolean](varCount)
    val core = ArrayBuffer(failed)
    seen(failed.variable) = true
    val pf = proof
    val reasons = ArrayBuffer.empty[Int] // for the proof: the reasons met, last first
    val zeros = ArrayBuffer.empty[Var] // and the level-0 variables
    var index = trail.length - 1
    while index >= 0 do
      val p = trail(index)
      index -= 1
      if seen(p.variable) && level(p.variable) == 0 then
        if pf != null then zeros += p.variable
      else if seen(p.variable) then
        reason(p.variable) match
          case Decision => core += p // an assumption: decisions above it are not seen
          case _ =>
            for l <- reasonClause(p).drop(1) do seen(l.variable) = true
            if pf != null then reasons += reasonId(p.variable)
    if pf != null then
      val hints = units(zeros).toArray ++ reasons.reverseIterator
      pf.conclusion = pf.add(Proof.Step.Derived(core.map(_.neg).toArray, hints))
    core.toArray

  /** Solves; `keepGoing` is asked at every conflict and decision, and `Unknown`
   *  follows its first `false` (a budget of steps, a deadline, ...), or a
   *  theory giving up. Solving again is allowed: the trail unwinds first, the
   *  learned clauses stay.
   */
  def solve(keepGoing: () => Boolean = () => true): Result = solve(Array.empty[Lit], keepGoing)

  /** Solves with `assumptions` decided first, in order — `Unsat` then means
   *  unsatisfiable together with them (the clauses alone may be satisfiable). A
   *  restart or a backjump undoes assumptions like decisions; they are
   *  re-decided on the way down.
   */
  def solve(assumptions: Array[Lit], keepGoing: () => Boolean): Result =
    backtrack(0)
    gaveUp = false
    lastCore = Array.empty
    if unsat then return Result.Unsat
    while true do
      val conflict = propagate()
      if gaveUp then return Result.Unknown
      if conflict != null then
        if !keepGoing() then return Result.Unknown
        if !resolve(conflict) then return Result.Unsat
      else if decisionLevel < assumptions.length then
        val a = assumptions(decisionLevel)
        if value(a.index) < 0 then
          lastCore = analyzeCore(a)
          return Result.Unsat // false under the assumptions before it
        else if value(a.index) > 0 then
          trailLim += trail.length // already implied: an empty level keeps the level-to-assumption count
          theory.push()
        else
          if !keepGoing() then return Result.Unknown
          decisions += 1
          trailLim += trail.length
          theory.push()
          enqueue(a, Decision)
      else
        val v = nextDecision()
        if v >= 0 then
          if !keepGoing() then return Result.Unknown
          decide(v)
        else
          theory.finalCheck() match
            case Theory.Result.Unknown => return Result.Unknown
            case Theory.Result.Conflict(reasons) =>
              if !resolve(lemma(reasons.map(_.neg).toArray)) then return Result.Unsat
            case Theory.Result.Split(lit) =>
              if !keepGoing() then return Result.Unknown
              while varCount <= lit.variable do newVar()
              require(value(lit.index) == 0, s"split on the assigned literal $lit")
              decisions += 1
              trailLim += trail.length
              theory.push()
              seen(lit.variable) = true
              enqueue(lit, Decision)
            case Theory.Result.Ok(implied) if implied.exists(l => value(l.index) == 0) =>
              for l <- implied if value(l.index) == 0 do enqueue(l, FromTheory)
            case Theory.Result.Ok(implied) =>
              implied.find(l => value(l.index) < 0) match
                case Some(l) => if !resolve(lemma(theoryClause(l))) then return Result.Unsat
                case None => return Result.Sat(Array.tabulate(varCount)(v => value(Lit(v).index) > 0))
    Result.Unsat
