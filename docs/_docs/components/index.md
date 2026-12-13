---
title: Components
extraCSS:
  - css/site.css
---

# Components

VIK is a stack of small modules, and each one is usable on its own: a tool that needs congruence closure, or a SAT solver with a theory of its own, or a simplex over the integers, can depend on that module alone.

| Module | Artifact | What it is | Page |
|---|---|---|---|
| `ch.epfl.lara.vik.egraph` | `vik-egraph` | Congruence closure with backtracking, explanations, disequalities and rules | [E-graph](egraph.md) |
| `ch.epfl.lara.vik.cdclt` | `vik-cdclt` | A CDCL SAT solver with a theory interface | [CDCL(T) solver](cdclt.md) |
| `ch.epfl.lara.vik.lia` | `vik-lia` | A simplex over the integers with branch and bound | [LIA solver](lia.md) |
| `ch.epfl.lara.vik.smtlib` (with `smtlib.sexpr`, the reader) | `vik-smtlib` | SMT-LIB 2 as written: the reader, sorts, terms, formulas, in and out | [SMT-LIB 2 parser and printer](smtlib.md) |
| `ch.epfl.lara.vik` | `vik` | The solver's trees and their lowering, the simplifier, the encoder, the theories, the solver and the session | [Solver](vik.md) |
| `ch.epfl.lara.vik.certificates` | `vik-certificates` | The certificates of the solver's `unsat` answers, which `proofs/lean` checks, and their CPC proofs | — |

Each module is an artifact of its own, published under `ch.epfl.lara`: its page shows how to install it. The [API documentation](../api/index.html) covers all of them.
