package ch.epfl.lara.vik

import ch.epfl.lara.vik.cdclt.Lit
import ch.epfl.lara.vik.egraph.EClassId

/** What the encoder knows of the proof of an `Unsat`
 *  ([[Solver.certificateInput]]): the data that `vik-certificates` writes as a
 *  certificate.
 */
private[vik] final case class ProofInput(
    declarations: collection.Map[String, (List[String], String)],
    introduced: collection.Map[String, String],
    sortOf: Term => String,
    classTerms: collection.Map[EClassId, Term],
    trueClass: EClassId,
    falseClass: EClassId,
    atoms: collection.IndexedSeq[(EClassId, EClassId) | Null],
    liaAtoms: collection.IndexedSeq[LiaTheory.Atom | Null],
    meanings: collection.IndexedSeq[Formula | Null],
    trueLit: Lit,
    unknowns: collection.Map[lia.Var, Term],
    liaVars: Int,
    liaForm: lia.Var => Map[lia.Var, lia.Rational],
    proof: cdclt.Proof,
    datatypes: List[Datatype],
    inputs: List[Formula],
    simplified: collection.Map[Formula, (Formula, List[(Formula, Simplifier.Eliminations)])],
    levels: List[(cdclt.Var, List[Formula])],
    assumed: List[cdclt.Var]
)
