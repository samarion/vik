---
title: CDCL(T) solver
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# CDCL(T) solver

A CDCL SAT solver with a theory interface: `ch.epfl.lara.vik.cdclt`. It decides the propositional structure of the [formulas](../theories/first-order-logic.md), and asks a theory about the atoms.

## Installation

The CDCL(T) solver is published as `ch.epfl.lara::vik-cdclt`, and depends on no other component. It needs Scala 3.10 or later.

With [Scala CLI](https://scala-cli.virtuslab.org), at the top of a source file:

```scala
//> using dep ch.epfl.lara::vik-cdclt:0.1.0
```

With [sbt](https://www.scala-sbt.org), in `build.sbt`:

```scala
libraryDependencies += "ch.epfl.lara" %% "vik-cdclt" % "0.1.0"
```

With [Mill](https://mill-build.org), in a module of `build.mill`:

```scala
def mvnDeps = Seq(mvn"ch.epfl.lara::vik-cdclt:0.1.0")
```

For Scala.js and Scala Native, see [Getting started](../index.md#installation).

## Using it

```scala
import ch.epfl.lara.vik.cdclt.{Lit, Solver, Theory}

val solver = Solver(numVars = 3)
solver.addClause(Lit(0), Lit(1))
solver.addClause(Lit(0, false), Lit(2))
solver.solve() // Sat(model) or Unsat
```

A theory implements `assertLit`, `propagate`, `finalCheck`, `explain`, `push` and `pop`: the solver asserts the literals in trail order, asks it to check after every round of boolean propagation, and expects either a conflict — literals that cannot hold together, learned as a clause — or the literals it implies, whose explanation is asked for lazily. `Theory.Result.Unknown` stops the search, which is how a budget is enforced.

`solve(keepGoing)` asks at every decision and conflict whether to go on, so a fuel or a deadline is a function you pass; `numPropagations` and `numClauseVisits` count the work between two questions, for a fuel that weighs it; `Solver(numVars, theory, restartInterval)` takes the Luby unit, which the tests use to restart at every conflict.

## What is in it

| Feature | | Notes |
|---|---|---|
| Two watched literals | ✓ | [1.7–4.6×](https://github.com/epfl-lara/vik/blob/main/bench/results/cdclt/2026-08-28-laraserver4-2wl.md) |
| First-UIP learning and backjumping | ✓ | trail invariants after CreuSAT |
| VMTF decisions, phase saving, Luby restarts | ✓ | [measured](https://github.com/epfl-lara/vik/blob/main/bench/results/cdclt/2026-08-28-laraserver4-restarts.md) (pigeonhole gets slower) |
| Theory interface: assert, propagate, explain lazily, push/pop, final check; backjump to a conflict's level | ✓ | [`7b748a8`](https://github.com/epfl-lara/vik/commit/7b748a8) |
| Assumptions, variables that grow, repeated solves | ✓ | decided first, in order, MiniSat's scheme; what the [persistent solver](https://github.com/epfl-lara/vik/blob/main/bench/results/smt/2026-08-31-laraserver4-incremental.md) and the unsat cores stand on |
| Learned clause minimization | ✗ | [within noise, 0.75× on pigeonhole](https://github.com/epfl-lara/vik/blob/main/bench/results/cdclt/2026-08-29-laraserver4-minimization.md) |
| Clause deletion | ✗ | would only help the hard tail (`SEQ009`); not worth the bookkeeping yet |
| VSIDS | ✗ | VMTF instead, as CaDiCaL and CreuSAT |
| A budget: `solve(keepGoing)` asked at every decision, conflict, pivot, propagation and branch; `Unknown` when it says stop | ✓ | `ch.epfl.lara.vik.Solver.solve(fuel)`: deterministic work, the steps and the propagations between them weighted by their cost, `Unknown(Fuel)`; a deadline is a `keepGoing` with a clock, `Unknown(Stopped)` |

Results: [cdclt benchmarks](https://github.com/epfl-lara/vik/tree/main/bench/results/cdclt).
