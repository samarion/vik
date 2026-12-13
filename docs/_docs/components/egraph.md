---
title: E-graph
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# E-graph

Congruence closure with backtracking, explanations and disequalities: the data structure under the [theory of uninterpreted functions](../theories/uninterpreted-functions.md), and the one the [datatype rules](../theories/datatypes.md) hang on. It is a module of its own — `ch.epfl.lara.vik.egraph` — with no dependency on the rest.

## Installation

The e-graph is published as `ch.epfl.lara::vik-egraph`, and depends on no other component. It needs Scala 3.10 or later.

With [Scala CLI](https://scala-cli.virtuslab.org), at the top of a source file:

```scala
//> using dep ch.epfl.lara::vik-egraph:0.1.0
```

With [sbt](https://www.scala-sbt.org), in `build.sbt`:

```scala
libraryDependencies += "ch.epfl.lara" %% "vik-egraph" % "0.1.0"
```

With [Mill](https://mill-build.org), in a module of `build.mill`:

```scala
def mvnDeps = Seq(mvn"ch.epfl.lara::vik-egraph:0.1.0")
```

For Scala.js and Scala Native, see [Getting started](../index.md#installation).

## Using it

```scala
import ch.epfl.lara.vik.egraph.{App, EGraph}
import scala.collection.immutable.ArraySeq

val eg = EGraph()
val f = eg.newClass()
val a = eg.newClass()
val b = eg.newClass()
val fa = eg.add(App(f, ArraySeq(a)))
val fb = eg.add(App(f, ArraySeq(b)))

eg.merge(a, b, reason = 1) // the reason is yours: a literal, an index, anything
eg.rebuild()
eg.find(fa) == eg.find(fb) // true, by congruence
eg.explain(fa, fb)         // ArrayBuffer(1): why they are equal
```

`disequate(a, b, reason)` records a disequality, `conflict` reports the merge that violated one with the reasons that led to it, and `push()`/`pop()` frame everything so a search can undo it. `Rules` is the hook the datatype theory uses: callbacks when a node is added and when two classes are merged, `derive` for an equality with its premises, `contradiction`, and a final check.

## What is in it

| Feature | | Notes |
|---|---|---|
| Dense `Int` ids, eager union-find (union by size, circular member lists) | ✓ | as Z3 and cvc5 |
| Deferred congruence rebuild with a pending list (egg) | ✓ | |
| `java.util.HashMap` as the congruence table | ✓ | 5% faster than Scala's, [measured](https://github.com/epfl-lara/vik/blob/main/bench/results/egraph/2026-08-28-laraserver4-scala-hashmap.md) |
| Backtracking: `push`/`pop` over an undo trail | ✓ | |
| Disequalities (forbid lists) and conflicts | ✓ | |
| Explanations: union tree, most recent edge below the LCA (LISA's scheme), linear LCA | ✓ | [`f3d89a4`](https://github.com/epfl-lara/vik/commit/f3d89a4) |
| Event log and per-class atom lists for theory propagation | ✗ | 1.8× on one instance, nothing elsewhere, 85 subtle lines: removed for readability ([`6badd0f`](https://github.com/epfl-lara/vik/commit/6badd0f) → [`bf015d6`](https://github.com/epfl-lara/vik/commit/bf015d6), [measurements](https://github.com/epfl-lara/vik/blob/main/bench/results/smt/2026-08-29-laraserver4-scan.md)) |
| Cached node hashes | ✗ | [no gain](https://github.com/epfl-lara/vik/blob/main/bench/results/egraph/2026-08-28-laraserver4-cached-hash.md) |
| Union-tree edges as flat arrays | ✗ | [no gain](https://github.com/epfl-lara/vik/blob/main/bench/results/egraph/2026-08-28-laraserver4-flat-edges.md) |
| Rules: callbacks on added nodes and merges, derived equalities with premises as justification, contradictions, a final check | ✓ | The datatype theory is such a rule set |

The explanations follow LISA's scheme — the most recent edge below the lowest common ancestor of the union tree, no re-rooting — and the closure itself is the eager union-find that z3 and cvc5 use, because undoing it is symmetric and cheap.

Results: [egraph benchmarks](https://github.com/epfl-lara/vik/tree/main/bench/results/egraph).
