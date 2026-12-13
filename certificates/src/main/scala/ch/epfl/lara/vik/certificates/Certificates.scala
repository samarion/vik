package ch.epfl.lara.vik
package certificates

import scala.collection.mutable.ArrayBuffer

/** The certificates of the `unsat` answers of a session with proofs: the
 *  session's solver made with `Solver(proofs = true)`, and this attached before
 *  its first command. From then on, each command's lowering is checked against
 *  a replay of it ([[LoweringCheck]]): a proof refutes the surface script only
 *  if every lowered assertion is the lowering of one, or a definition of a
 *  minted symbol.
 *
 *  With `keep`, each `unsat` writes its certificate at once, for [[proof]] to
 *  return after later commands (a `pop` drops what the proof's script is made
 *  of).
 *
 *  {{{
 *  val session = Session(Solver(proofs = true))
 *  val certificates = Certificates(session)
 *  session.run("(declare-const p Bool) (assert p) (assert (not p)) (check-sat)")
 *  certificates.proof() // Right("(vik-proof 1 ...)")
 *  }}}
 */
final class Certificates(session: Session, keep: Boolean = false):
  require(session.solver.proofs, "a session without proofs: its solver needs `proofs = true`")
  require(session.recorder == null, "a session with certificates already")

  private val loweringCheck = LoweringCheck()
  private val loweringErrors = ArrayBuffer.empty[String]
  private var last: Option[Either[String, String]] = None

  session.recorder = new Session.Recorder:
    def command(c: smtlib.Command, lowered: List[Command], made: List[Lowering.Intro]): Unit =
      // Past a failed check the checker's state is no longer the lowering's: its later errors would only echo it.
      if loweringErrors.isEmpty then
        for error <- loweringCheck.command(c, lowered, made) do loweringErrors += s"lowering: $error"
    def discard(): Unit = loweringCheck.discard()
    def unsat(): Unit = if keep then last = Some(now())

  /** The errors of the checks of the lowering so far, then those of the
   *  solver's proof of its last unsat ([[Solver.checkProof]]).
   */
  def check(): List[String] = loweringErrors.toList ++ session.solver.checkProof()

  /** The certificate of the last `Unsat`, an S-expression from the script the
   *  check saw to its lowering and the solver's proof of it (see
   *  [[ProofExport]]), or why it cannot be written. Right after the check, or
   *  at any time with `keep`. `proofs` writes it as Lean files.
   */
  def proof(): Either[String, String] =
    if keep then last.getOrElse(Left("no unsat"))
    else now()

  /** The proof of the last `Unsat` in CPC, cvc5's Cooperating Proof Calculus,
   *  with the rules of `proofs/cpc/Vik.eo` ([[Cpc]]), or why it cannot be
   *  written: [[proof]]'s certificate, translated. Compact unless `compact` is
   *  false, which writes plain CPC, the rules of cvc5's `Cpc.eo` only but
   *  `vik_lower`. It covers Booleans and uninterpreted functions so far.
   */
  def cpc(compact: Boolean = true): Either[String, String] =
    proof().flatMap { certificate =>
      try Right(Cpc(certificate, compact))
      catch
        case e: Cpc.Unsupported => Left(s"no CPC proof yet: ${e.getMessage}")
        case e: Cpc.Malformed => Left(s"malformed certificate: ${e.getMessage}")
    }

  private def now(): Either[String, String] =
    if loweringErrors.nonEmpty then Left(loweringErrors.head)
    else
      for
        surface <- loweringCheck.surface()
        input <- session.solver.certificateInput()
        certificate <- ProofExport(input, Some(surface))
      yield certificate
