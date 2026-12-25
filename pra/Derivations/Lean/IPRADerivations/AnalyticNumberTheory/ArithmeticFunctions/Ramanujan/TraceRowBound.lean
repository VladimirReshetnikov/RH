import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceRow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceCoordinateBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryError
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScaling
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.Foundations.GeneratedModels.Derivations

/-! # Testing the rational trace row one power at a time -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalDivision (subtract subtract_congr)
open RationalEmbeddedLength (entries)
open RationalGaussianEmbedding (embed embed_congr bounded_abs_iff)
open RationalMatrixAlgebra (cell_congr)
open RationalMatrixMagnitude (entries_of_cells)
open RationalMatrixScaling (scaleMat scaleMat_at)
open RationalMatrixTraceAndProjectors (matSub matSub_at)
open RationalSignedInteger (natCode)

variable {M : PRAModel} {x : M.V} {P c h p Q Y B : PTm 1}

theorem traceRow_bound (hP : le (succ two) P ∈ theory M x) (hc : le one c ∈ theory M x)
    (hQ : le one Q ∈ theory M x) (hp : le (realPrecision P Q) p ∈ theory M x)
    (obs : ∀ k, lt k h ∈ theory M x →
      bounded (embed (subtract (multiply (natCode Q) (realSum p P k))
        (multiply (natCode c) (cell Y zero k)))) B one ∈ theory M x) :
    entries (matSub (scaleMat (natCode Q) (traceRow P c h) one h) Y one h) one h
      (one + two*B) ∈ theory M x := by
  apply entries_of_cells
  intro i k hi hk
  ipra_derive [hP,hc,hQ,hp,hi,hk,a := obs k hk]
  have idx := LeanProofs.IPRA.Order.eq_zero_of_lt_one hi
  have hz := lt_congr idx (.eqRefl _) hi
  have left := (scaleMat_at (natCode Q) (traceRow P c h) one h zero k hz hk).eqTrans
    (multiply_congr (.eqRefl _) (traceRow_at P c hk))
  apply (bounded_abs_iff _ _ (le_refl one)).iffMp
  have read := (cell_congr (.eqRefl (matSub (scaleMat (natCode Q) (traceRow P c h) one h) Y one h))
    idx (.eqRefl k)).eqTrans
    ((matSub_at _ _ _ _ _ _ hz hk).eqTrans (subtract_congr left (.eqRefl _)))
  exact bound_congr (embed_congr read.eqSymm) (.eqRefl _) (.eqRefl _)
    (coordinate_bound hP hc hQ hp a)

#print axioms traceRow_bound

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
