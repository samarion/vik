package ch.epfl.lara.vik

import ch.epfl.lara.vik.smtlib.{Parser, Printer}

/** `:named` assertions and `get-unsat-core`. */
class CoresTest extends munit.FunSuite:
  private def run(text: String): List[String] = Session.run(Parser.parse(text))

  test("a core is available after an unsat check only, until the problem changes"):
    // An assertion, a declaration, a level, a reset leave unsat mode (issue 51).
    val s = Session()
    s.run(
      "(set-option :produce-unsat-cores true) (declare-const p Bool) (assert (! p :named a)) (assert (! (not p) :named b))"
    )
    assertEquals(s.run("(check-sat) (get-unsat-core) (get-unsat-core)"), List("unsat", "(a b)", "(a b)"))
    val error = "(error \"unsat core is not available\")"
    assertEquals(s.run("(assert (! p :named c)) (get-unsat-core)"), List(error))
    assertEquals(s.run("(check-sat) (declare-const q Bool) (get-unsat-core)"), List("unsat", error))
    assertEquals(s.run("(check-sat) (push 1) (get-unsat-core) (pop 1) (get-unsat-core)"), List("unsat", error, error))
    assertEquals(s.run("(check-sat) (reset-assertions) (get-unsat-core)"), List("unsat", error))

  test("the core names the guilty assertions"):
    val responses = run("""
      (set-logic QF_UF)
      (declare-sort U 0)
      (declare-const a U)
      (declare-const b U)
      (declare-const c U)
      (assert (! (= a b) :named ab))
      (assert (! (= b c) :named bc))
      (assert (! (distinct a c) :named ac))
      (assert (= a a))
      (check-sat)
      (get-unsat-core)""")
    assertEquals(responses.head, "unsat")
    val core = responses(1).stripPrefix("(").stripSuffix(")").split(" ").filter(_.nonEmpty).toSet
    assertEquals(core, Set("ab", "bc", "ac"))

  test("a satisfiable check clears the core; an innocent name stays out"):
    val responses = run("""
      (set-logic QF_LIA)
      (declare-const x Int)
      (declare-const y Int)
      (assert (! (<= x 0) :named low))
      (assert (! (<= 5 y) :named other))
      (check-sat)
      (assert (! (<= 1 x) :named high))
      (check-sat)
      (get-unsat-core)""")
    assertEquals(responses, List("sat", "unsat", "(low high)"))

  test("the printer round-trips a named assertion"):
    val text = "(set-logic QF_UF)\n(declare-const p Bool)\n(assert (! p :named goal))\n(check-sat)\n"
    val script = Parser.parse(text)
    assertEquals(Parser.parse(Printer.print(script)), script)

  test("a named assertion dies with its level"):
    val responses = run("""
      (set-logic QF_UF)
      (declare-const p Bool)
      (push 1)
      (assert (! p :named a))
      (check-sat)
      (pop 1)
      (assert (not p))
      (check-sat)""")
    assertEquals(responses, List("sat", "sat"))

  test("a named assertion sees the constants the simplification defined away"):
    val responses = run("""
      (set-logic QF_UF)
      (declare-sort U 0)
      (declare-const x U)
      (declare-const y U)
      (declare-const z U)
      (assert (and (= x y) (distinct y z)))
      (assert (! (= x z) :named xz))
      (check-sat)
      (get-unsat-core)""")
    assertEquals(responses, List("unsat", "(xz)"))

  test("no core after a check that did not conclude (issue 32)"):
    val responses = run("""
      (set-logic QF_UF)
      (set-option :produce-unsat-cores true)
      (declare-const p Bool)
      (declare-const q Bool)
      (assert (! p :named a1))
      (assert (! (not p) :named a2))
      (check-sat)
      (get-unsat-core)
      (pop 0)
      (set-option :rlimit 1)
      (push 1)
      (assert (! (or p q) :named b1))
      (check-sat)
      (get-unsat-core)
    """)
    assertEquals(responses, List("unsat", "(a1 a2)", "unknown", "(error \"unsat core is not available\")"))
