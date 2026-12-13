# The Verification Intermediate Kit (VIK)

VIK is a small and reasonably fast SMT solver for quantifier-free formulas, written in Scala 3. It runs on the JVM, in the browser and as a native binary.

## Getting Started

The [Getting started](https://epfl-lara.github.io/vik/) page shows how to run VIK on an SMT-LIB script and how to use it from Scala, with Scala CLI, sbt or Mill. The [Tour](https://epfl-lara.github.io/vik/tour.html) goes through what VIK answers, one theory at a time.

## Theories

VIK decides the following theories, and supports their combinations:

- [First-order logic](https://epfl-lara.github.io/vik/theories/first-order-logic.html)
- [Uninterpreted functions](https://epfl-lara.github.io/vik/theories/uninterpreted-functions.html)
- [Datatypes](https://epfl-lara.github.io/vik/theories/datatypes.html)
- [Integer arithmetic](https://epfl-lara.github.io/vik/theories/integers.html)
- [Real arithmetic](https://epfl-lara.github.io/vik/theories/reals.html)
- [Bit-vectors](https://epfl-lara.github.io/vik/theories/bit-vectors.html)
- [Arrays](https://epfl-lara.github.io/vik/theories/arrays.html)

## Components

Each component is a module usable on its own:

- [E-graph](https://epfl-lara.github.io/vik/components/egraph.html)
- [CDCL(T) solver](https://epfl-lara.github.io/vik/components/cdclt.html)
- [LIA solver](https://epfl-lara.github.io/vik/components/lia.html)
- [SMT-LIB 2 parser and printer](https://epfl-lara.github.io/vik/components/smtlib.html)
- [Solver](https://epfl-lara.github.io/vik/components/vik.html)

## Evaluation

The [evaluation](https://epfl-lara.github.io/vik/evaluation.html) measures what VIK costs against z3, cvc5, princess and SMTInterpol, as a library in a warm process and as a new process per question.

## API

The [API documentation](https://epfl-lara.github.io/vik/api/index.html) covers the five modules.

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) describes the packages of the repository and what building them requires, and says how to run the tests, the benchmarks, the documentation site and the playgrounds.

## References and Inspirations

- Sarek Høverstad Skotåm. [*CreuSAT: Using Rust and Creusot to create the world's fastest deductively verified SAT solver*](https://www.duo.uio.no/handle/10852/96757) (master's thesis, University of Oslo, 2022) and [CreuSAT](https://github.com/sarsko/CreuSAT) (with Robinson, a verified DPLL solver): the trail as a stack with invariants (reason clauses post-unit with the implied literal first, learned clauses as resolvents keeping the database equisatisfiable, SAT as a complete conflict-free assignment), which `cdclt` follows to stay verifiable.
- Bruno Dutertre and Leonardo de Moura. [*A Fast Linear-Arithmetic Solver for DPLL(T)*](https://doi.org/10.1007/11817963_11) (CAV 2006): the simplex of `lia`, with the tableau set up once and bounds as the only backtracked state, and its explanations from the bounds of a violated row.
- Alberto Griggio. [*A Practical Approach to Satisfiability Modulo Linear Integer Arithmetic*](https://doi.org/10.3233/SAT190086) (JSAT 2012): the exact test of the integer equations that `lia` runs once branch and bound slides, and the tightening of the bounds by what the solved equations leave of each unknown.
- Christos H. Papadimitriou. [*On the Complexity of Integer Programming*](https://doi.org/10.1145/322276.322287) (JACM 1981): the small-model bound whose box makes `lia`'s branch and bound a decision procedure for pure integers, fuel allowing.
- Robert Nieuwenhuis, Albert Oliveras and Cesare Tinelli. [*Solving SAT and SAT Modulo Theories: From an Abstract Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*](https://doi.org/10.1145/1217856.1217859) (JACM 2006): the CDCL(T) architecture of `cdclt`, whose theory interface follows Z3's `theory` and cvc5's `Theory` (assert literals in trail order, propagate with conflicts and implied literals, explain lazily, push and pop per decision level).
- Robert Nieuwenhuis and Albert Oliveras. [*Proof-Producing Congruence Closure*](https://doi.org/10.1007/978-3-540-32033-3_33) (RTA 2005): explanations of equalities from a proof forest whose edges carry the equated terms and a reason (an input equality or a congruence).
- Simon Guilloud, Sankalp Gambhir and Viktor Kunčak. [`Congruence.scala`](https://github.com/epfl-lara/lisa/blob/58cc866dfb23645e8d40108ed18a8225c8e6424c/lisa-sets/src/main/scala/lisa/automation/Congruence.scala) in [LISA](https://github.com/epfl-lara/lisa): a proof-producing congruence closure that reads explanations off the union tree, splitting at the most recent union on the path to the lowest common ancestor instead of re-rooting a proof forest. `EGraph.explain` does the same.
- George Zakhour, Pascal Weisenburger, Jahrim Gabriele Cesario and Guido Salvaneschi. [*Dis/Equality Graphs*](https://doi.org/10.1145/3704913) (POPL 2025): disequalities as per-class "forbid lists" (after Greg Nelson, *Techniques for Program Verification*, PhD thesis, Stanford, 1980), moved along on merge, a conflict being a class that forbids itself. Used by `EGraph.disequate`.
- Nikolaj Bjørner, Clemens Eisenhofer, Arie Gurfinkel, Nuno P. Lopes, Leonardo de Moura, Lev Nachmanson and Christoph Wintersteiger. [*Z3 Internals (Draft)*](https://z3prover.github.io/papers/z3internals.html).
- Zachary DeVito. [*Intro to EGraphs*](https://colab.research.google.com/drive/1tNOQijJqe5tw-Pk9iqd6HHb2abC5aRid) (`egraphs_example.ipynb`): a Google Colab notebook with an executable Python prototype of the e-graph described in the [egg paper](https://egraphs-good.github.io).
- Sankalp Gambhir. [*smt-lia-pl-seminar*](https://github.com/sankalpgambhir/smt-lia-pl-seminar): building a small SAT solver with theory support from scratch. Talk given at the EPFL graduate PL seminar, 2025-05-13 and 2025-05-20.
- Matthieu Bovel and Solal Pirelli. [*paper-test-implementation*](https://github.com/mbovel/formal-verification-project/tree/main/paper-test-implementation): a toy optimizing DPLL solver in Scala, following Robert Nieuwenhuis and Albert Oliveras' [*On SAT modulo theories and optimization problems*](https://dl.acm.org/doi/10.1007/11814948_18) (SAT 2006). Part of *Minimizing Stainless counter-examples*, CS550 Formal Verification course project, EPFL, Winter 2021–2022.
