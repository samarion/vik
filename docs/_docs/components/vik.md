---
title: Solver
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# Solver

`ch.epfl.lara.vik` plugs the parts together, starting with its own trees: the solver's term language — integers in linear normal form — that the surface language of [`ch.epfl.lara.vik.smtlib`](smtlib.md) cannot reach except through `Lowering`, one function from script to script. The lowering is the compiler: names become indices and substitutions, chained atoms become pairwise bounds, a term-level `ite` a defined constant, rational literals defined `Real` constants, [bit-vectors](../theories/bit-vectors.md) linear integer arithmetic — and what the fragment excludes is rejected here, with a message. Then the polarity-aware [simplifier](../theories/first-order-logic.md) that runs before encoding, the encoder (Tseitin, atoms, the theory combination, the lemmas of datatypes and arrays), the theories over [the e-graph](egraph.md) and [the LIA solver](lia.md) driven by [the CDCL(T) loop](cdclt.md), models, and the session that runs a script — either language, in pieces — on a solver.

## Installation

The solver is published as `ch.epfl.lara::vik`, which brings the other components with it. It needs Scala 3.10 or later.

With [Scala CLI](https://scala-cli.virtuslab.org), at the top of a source file:

```scala
//> using dep ch.epfl.lara::vik:0.1.0
```

With [sbt](https://www.scala-sbt.org), in `build.sbt`:

```scala
libraryDependencies += "ch.epfl.lara" %% "vik" % "0.1.0"
```

With [Mill](https://mill-build.org), in a module of `build.mill`:

```scala
def mvnDeps = Seq(mvn"ch.epfl.lara::vik:0.1.0")
```

For Scala.js and Scala Native, see [Getting started](../index.md#installation).

## Using it

```scala
import ch.epfl.lara.vik.Session

val s = Session()
s.run("(declare-const x Int) (declare-const y Int)") // any commands, as text; the responses come back
s.assert("(< x y)")                                  // in the scope the earlier pieces declared
s.checkSat()                                         // Some(true); None for unknown
s.assert(formula)                                    // a `ch.epfl.lara.vik.smtlib.Formula`, lowered the same way
```

A `Session` keeps one parser, one lowering and one `Solver` alive together, so the declarations, macros and defined constants of one piece serve the next; `push`, `pop`, `model()` and `unsatCore` are the same commands as calls, and an `Smt2Error` names a symbol the text has not declared. `Session.run(script)` runs a whole parsed script in a session of its own and returns the responses, and `Session.answers(script, fuel = ...)` gives `Some(true)`, `Some(false)` or `None` per `check-sat`.

Under the session is the `Solver`, which takes terms and formulas built directly, as in [Getting started](../index.md). `push()` and `pop()` frame the assertions that change between two questions, which is what a verifier does with a path condition:

```scala
solver.push()
solver.assert(x < y)
solver.solve() // decided with the assertions of both levels
solver.pop()   // back to what was asserted before the push
```

Sorts are values of `Sort`: `Sort.Int`, `Sort.Bool`, `Sort.Named("U")` for an uninterpreted sort or a datatype you declared, `Sort.IntRange(0, 255)` for the integers of a range. `Formula` has `Eq`, `Le`, `Pred`, the connectives and `Ite`; the companion adds `Lt`, `Ge`, `Gt`, `IntEq`, `Distinct`; the operators `===`, `!==`, `<=`, `<`, `>=`, `>`, `+`, `-`, `*` build terms and formulas as they read.

## Budgets

`(set-option :rlimit n)` gives each `check-sat` a fuel of `n` units of work. The work is counted, not timed, so the same script gives the same answer on every machine. What counts is the steps of the search and, by their cost, what happens between them: Boolean propagation, congruence closure, explanations, arithmetic past 64 bits. A unit is about 4 ns on the JVM.

`(set-option :timeout n)` gives each `check-sat` a time of `n` milliseconds, for interactive use.

Past either bound, the answer is `unknown`, and `(get-info :reason-unknown)` says `resourceout` or `timeout`.

In Scala, `solve(fuel)` bounds the work in the same units (`spent` says how much was done) and answers `Result.Unknown(Reason.Fuel)` beyond it. `solve(keepGoing)` takes the decision itself, so a deadline or a cancellation is a function you write.

## Models and cores

A script can also ask why and what. After an `unsat`, `(get-unsat-core)` names the guilty `(assert (! ... :named n))` assertions: re-asserting just those, with the unnamed assertions, stays unsat. The core is not minimal — it is the set of named assertions the search actually used — only named assertions appear in it, it is empty when the unnamed assertions alone are unsat, and a named assertion lives and dies with the `push` level that asserted it. After a `sat`, `(get-model)` prints a `define-fun` per declared constant and function, and `(get-value (t ...))` evaluates terms under that model (a script that never asks pays nothing for models; in Scala, `solver.produceModels` says whether a `Sat` takes one). In Scala the same is `solver.unsatCore`, `solver.model()`, `model.value(term)` and `model.holds(formula)` on a [`ch.epfl.lara.vik.Solver`](https://epfl-lara.github.io/vik/api/ch/epfl/lara/vik.html), which keeps one engine across the `check-sat`s of a script: what one check learns, the next one keeps.

What a model holds: every declared constant, of every sort — an integer, a rational `(/ 1 3)`, a Boolean, an element `@U!0` of an uninterpreted sort, a constructor term for a datatype; and a finite graph per declared function or array, as an `ite` chain over the applications the assertions mention, with a default for the rest. A bit-vector is printed as one, `#b0100`, at the sort the script declared. The constants the lowering introduces (`.ite!1`, `.bv!2`) stay out: their names start with `.`, which SMT-LIB reserves for the solver, and a script cannot declare such a name. `get-value` evaluates any term the script could assert, operations included. After an `unsat` or `unknown`, the answer is `(error "no model")`.

```smt2
(declare-const x Int)
(assert (! (<= x 2) :named low))
(assert (! (<= 4 x) :named high))
(check-sat)
(get-unsat-core)
```

```smt2
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(assert (= (f a) a))
(check-sat)
(get-model)
(get-value ((f (f a))))
```

## Model check

`(set-option :check-models true)`, cvc5's name for it, checks every `sat` before it is answered. The check is off by default, since it builds a model at every `sat`.

```smt2
(set-option :check-models true)
(declare-const x Int)
(declare-const y Int)
(assert (< x y (+ x 2)))
(check-sat)
```

VIK builds the model and evaluates the assertions in force, and the assumptions of a `check-sat-assuming`, twice: as VIK lowered them for its solver, and as the script wrote them, the way `get-value` evaluates a term.

When an assertion is not true at either level, VIK cannot back its `sat` with a model. It answers `unknown` instead, followed by `(error "model check: ...")`, which names the assertion and its value. `(get-info :reason-unknown)` gives the same text, and there is no model to get.

Such an error is a bug of VIK, never of the script: please [report it](https://github.com/epfl-lara/vik/issues). One that names a `lowered assertion` comes from the search or the model, and one that names an `assertion` from the lowering.

In Scala, `Session(checkModels = true)` turns the check on, and `Solver.checkModels` does the same for the solver alone, where a failed check is an `Unknown` with the reason `Model`.

## Corpus

The corpus of SMT-LIB files that the tests play is in [corpus/](https://github.com/epfl-lara/vik/tree/main/corpus), with one test per file: it holds the instances of the benchmarks, a sample of every family of the SMT-LIB release spread over the sizes (about two thirds that VIK answers, one third that it does not, on `ignore.txt` with the reason), and the regression suites of cvc5, z3 and princess, each file keeping its origin and its licence. The corpus test runs with the model check on.
