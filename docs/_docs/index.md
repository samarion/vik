---
title: Getting started
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# Getting started

VIK is a small and reasonably fast SMT solver for quantifier-free formulas, written in Scala 3.

It runs on the JVM, in the browser and as a native binary.

## Command line

VIK runs [SMT-LIB 2](https://smt-lib.org) scripts. With [Scala](https://www.scala-lang.org/download/) 3.6 or later installed, the following command downloads VIK and runs it on `problem.smt2`:

```sh
scala run -S 3.10 --dep ch.epfl.lara:vik_3:0.1.0 -- problem.smt2
```

For example, if `problem.smt2` contains this script:

```smt2
(declare-const x Int)
(declare-const y Int)
(assert (< 0 x y))
(assert (= (+ x y) 10))
(check-sat)
(get-model)
```

then the command prints `sat` and a model:

```text
sat
((define-fun x () Int 4) (define-fun y () Int 6))
```

<aside class="info"><span class="icon"></span><span>The snippets of this site run in your browser: press the <strong>play button</strong> in the corner of a block. You can also edit a snippet and run it again.</span></aside>

## Scala API

VIK can also be used as a library from Scala.

### Installation

VIK is published as `ch.epfl.lara::vik` for the JVM, Scala.js and Scala Native. It needs Scala 3.10 or later.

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

On Scala.js and Scala Native, the coordinates take one more separator: `ch.epfl.lara::vik::0.1.0` with Scala CLI and Mill, `%%%` with sbt.

### Solver

A `Solver` takes terms and formulas built in Scala:

```scala
import ch.epfl.lara.vik.{Solver, Sort, Term, <=, !==}
import ch.epfl.lara.vik.Term.{App, Const}

val solver = Solver()
solver.declare("f", List(Sort.Int), Sort.Int)
solver.declare("x", Nil, Sort.Int)
solver.declare("y", Nil, Sort.Int)

val (x, y) = (Const("x"), Const("y"))
def f(t: Term) = App(Const("f"), List(t))

solver.assert(x <= y)
solver.assert(y <= x)
solver.assert(f(x) !== f(y))
println(solver.solve()) // Unsat
```

### Session

A `Session` takes SMT-LIB text, piece by piece, and keeps one solver across the pieces:

```scala
import ch.epfl.lara.vik.Session

val session = Session()
session.run("(declare-fun f (Int) Int) (declare-const x Int) (declare-const y Int)")
session.assert("(and (<= x y) (<= y x))")
session.assert("(not (= (f x) (f y)))")
println(session.checkSat()) // Some(false): unsat
```

## Theories

VIK decides the following theories, and supports their combinations:

- [First-order logic](theories/first-order-logic.md)
- [Uninterpreted functions](theories/uninterpreted-functions.md)
- [Datatypes](theories/datatypes.md)
- [Integer arithmetic](theories/integers.md)
- [Real arithmetic](theories/reals.md)
- [Bit-vectors](theories/bit-vectors.md)
- [Arrays](theories/arrays.md)

## Components

Each component is a module usable on its own:

- [E-graph](components/egraph.md)
- [CDCL(T) solver](components/cdclt.md)
- [LIA solver](components/lia.md)
- [SMT-LIB 2 parser and printer](components/smtlib.md)
- [Solver](components/vik.md)

## Where to go next

- [Tour](tour.md): each theory on an example, then incremental use, models and cores, and budgets.
- [Non-features](non-features.md): what VIK does not do, and what happens when a script asks for it.
- [Evaluation](evaluation.md): what it costs, warm and cold, against z3, cvc5, princess and SMTInterpol.
- The [API documentation](api/index.html) of the five modules, and the [repository](https://github.com/epfl-lara/vik).
