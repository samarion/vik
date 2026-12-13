---
title: Tour
extraJS:
  - js/snippets.js
extraCSS:
  - css/site.css
---

# Tour

Every script below runs in your browser: press the play button in the corner of a block. You can also edit a script and run it again.

## First-order logic

Every question is a formula: the connectives, over Boolean constants and the atoms of the theories below.

```smt2
(declare-const p Bool)
(declare-const q Bool)
(assert (=> p q))
(assert p)
(assert (not q))
(check-sat)
```

Read more: [First-order logic](theories/first-order-logic.md).

## Uninterpreted functions

Congruence: equal arguments give equal results, and that is all the solver assumes about `f`.

```smt2
(declare-sort U 0)
(declare-fun f (U U) U)
(declare-const a U)
(declare-const b U)
(assert (= a b))
(assert (not (= (f a b) (f b a))))
(check-sat)
```

Read more: [Uninterpreted functions](theories/uninterpreted-functions.md).

## Datatypes

Constructors are injective and distinct, selectors and testers follow them, and no value contains itself.

```smt2
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(declare-const l List)
(assert (= l (cons 1 (cons 2 nil))))
(assert (= (head (tail l)) 3))
(check-sat)
```

```smt2
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(declare-const l List)
(assert (= l (cons 1 l)))
(check-sat)
```

Read more: [Datatypes](theories/datatypes.md).

## Integer arithmetic

Bounds on linear combinations, decided by a simplex over the integers with branch and bound.

```smt2
(declare-const x Int)
(declare-const y Int)
(assert (<= (+ (* 2 x) (* 3 y)) 10))
(assert (>= (+ x y) 4))
(assert (>= x 0))
(assert (>= y 0))
(check-sat)
```

Integrality matters: the same system over the rationals has a solution, over the integers it does not.

```smt2
(declare-const x Int)
(assert (< (* 2 x) 3))
(assert (> (* 2 x) 1))
(check-sat)
```

Read more: [Integer arithmetic](theories/integers.md).

## Real arithmetic

`Real` is the same simplex without the integrality; `to_real`, `to_int` and `is_int` cross between the two.

```smt2
(declare-const x Real)
(assert (< (* 2 x) 3))
(assert (> (* 2 x) 1))
(check-sat)
(get-value (x))
```

Read more: [Real arithmetic](theories/reals.md).

## Bit-vectors

`QF_BV` is lowered to integers: additions modulo, comparisons, masks, `extract`, `concat`, extensions as arithmetic, where wide vectors cost no more than narrow ones, and the bit-level operations — `bvand`, `bvor`, `bvxor`, a product or a shift or a division by an unknown — as the bits of their operands, Booleans the SAT solver decides.

```smt2
(set-logic QF_BV)
(declare-const a (_ BitVec 64))
(declare-const b (_ BitVec 64))
(assert (bvult a b))
(assert (bvult b a))
(check-sat)
```

Read more: [Bit-vectors](theories/bit-vectors.md).

## Arrays

`select` and `store` follow the read-over-write axioms, and two arrays that differ differ at some index.

```smt2
(declare-const a (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(assert (= (select (store a i 1) j) 2))
(assert (= i j))
(check-sat)
```

Read more: [Arrays](theories/arrays.md).

## Combinations

Theories exchange what they know about the terms they share. Here `x = y` follows from arithmetic, and congruence then equates the two applications of `f`:

```smt2
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y x))
(assert (not (= (f x) (f y))))
(check-sat)
```

The same between datatypes and arithmetic: equal pairs have equal fields, which the order then contradicts.

```smt2
(declare-datatype Pair ((pair (first Int) (second Int))))
(declare-const p Pair)
(declare-const q Pair)
(assert (= p q))
(assert (< (first p) (first q)))
(check-sat)
```

Read more: [Integer arithmetic](theories/integers.md), which describes the combination with uninterpreted functions.

## Incremental use

`push` and `pop` keep the work done so far; each `check-sat` answers the assertions of the levels below it.

```smt2
(declare-const x Int)
(assert (> x 0))
(check-sat)
(push 1)
(assert (< x 0))
(check-sat)
(pop 1)
(check-sat)
```

## Models and cores

After `sat`, `get-model` and `get-value` give the values:

```smt2
(declare-datatype List ((nil) (cons (head Int) (tail List))))
(declare-fun f (Int) Int)
(declare-const l List)
(assert (= (head l) (f 3)))
(assert (> (f 3) 4))
(check-sat)
(get-model)
(get-value ((f 3) (f 4)))
```

After `unsat`, `get-unsat-core` gives the `:named` assertions that the search used:

```smt2
(declare-const x Int)
(declare-const y Int)
(assert (! (<= x 2) :named low))
(assert (! (<= 4 x) :named high))
(assert (! (<= 4 y) :named other))
(check-sat)
(get-unsat-core)
```

Read more: [Models and cores](components/vik.md#models-and-cores) and [Model check](components/vik.md#model-check) on the Solver page.

## Budgets

`:rlimit` bounds the work of each `check-sat`, and `:timeout` its time in milliseconds. Past the bound, the answer is `unknown`:

```smt2
(set-option :rlimit 1)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (or (= (f x) 1) (= (f y) 2)))
(assert (< x y))
(check-sat)
(get-info :reason-unknown)
```

The work is counted, not timed, so the answer is the same on every machine.

Read more: [Budgets](components/vik.md#budgets) on the Solver page.
