---
title: SMT-LIB 2 parser and printer
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# SMT-LIB 2 parser and printer

`ch.epfl.lara.vik.smtlib` is the language: SMT-LIB 2 as written, with precise types — a `Sort` enum, `Term` and `Formula` trees whose operations are enums per theory (`ArithOp`, `BvOp`, the comparisons), n-ary where the standard's `:left-assoc` and `:chainable` make applications n-ary, `let` with its names, `match` read as testers and selectors. The parser reads and sorts; it compiles away sort parameters and `match`, and rewrites nothing else — the solver's [lowering](vik.md) compiles the trees. It depends on nothing; the solver depends on it, not the other way around.

## Installation

The parser and printer are published as `ch.epfl.lara::vik-smtlib`, and depend on no other component. It needs Scala 3.10 or later.

With [Scala CLI](https://scala-cli.virtuslab.org), at the top of a source file:

```scala
//> using dep ch.epfl.lara::vik-smtlib:0.1.0
```

With [sbt](https://www.scala-sbt.org), in `build.sbt`:

```scala
libraryDependencies += "ch.epfl.lara" %% "vik-smtlib" % "0.1.0"
```

With [Mill](https://mill-build.org), in a module of `build.mill`:

```scala
def mvnDeps = Seq(mvn"ch.epfl.lara::vik-smtlib:0.1.0")
```

For Scala.js and Scala Native, see [Getting started](../index.md#installation).

## Using it

Underneath is the reader, `sexpr.SExprParser.parse`, which turns text into `SExpr`s in one pass with no token list materialised. That is the standard's own category (SMT-LIB 2.6, 3.2: every syntactic category is a specialization of `⟨s_expr⟩`), and the tree holds its lexical classes — a symbol, a keyword, a numeral, a decimal, a hexadecimal or binary literal, a string, a list — each carrying what it means rather than how it was written, and writing itself back the way SMT-LIB reads it. It is usable alone:

```scala
import ch.epfl.lara.vik.smtlib.sexpr.SExprParser

SExprParser.parse("(a (b c)) (d)") // two lists: (a (b c)) and (d)
```

```scala
import ch.epfl.lara.vik.smtlib.{Parser, Printer}

val script = Parser.parse("(declare-const x Int) (assert (> x 2)) (check-sat)")
Printer.print(script)       // the script as written: nothing is rewritten at parse time
```

`Printer.print` writes the tree back as SMT-LIB, faithfully. The compilation to the solver's trees belongs to [the solver](vik.md) — `ch.epfl.lara.vik.lower file.smt2` prints a script that way, and `(get-assertions)` in a running script answers with the lowered stack.

The front end supports what the theories support: `declare-sort`, `declare-sort-parameter`, `define-sort`, `declare-fun`, `declare-const`, `define-fun`, `declare-datatype(s)` (`par` included), `match`, `as`, `assert` (with `:named`), `check-sat`, `check-sat-assuming`, `push`, `pop`, `get-model`, `get-value`, `get-unsat-core`, `get-assertions`, `reset-assertions`, `reset`, `set-logic`, `set-info`, `set-option` and `get-info`.
