import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicComposition

/-! # Nonidentity signed shifts of exponent below h have zero trace -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matNeg matNeg_at matNeg_congr_matEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_negative_congr)
open RationalFiniteSum (sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody matTrace_zero
  matTrace_congr_matEq matTrace_neg)
open RationalStarAlgebraTraceForm (stdCol_off)
open private ratEq_neg_zero from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalExceptional

variable {n : ℕ} {Γ : List (Fm PTm n)} {h t j A : PTm n}

private theorem high_zero (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j h)
    (high : Γ ⊢[PRAAx] le h (t+j)) :
    Γ ⊢[PRAAx] rationalEq (cell (power h (t+j)) j zero) scalarZero := by
  have split := split_high high (add_bound (le_of_lt ht) hj)
  have strict : Γ ⊢[PRAAx] lt (monus (t+j) h) j := by ipra_le! with [ht,split.andE₁]
  have off := stdCol_off _ _ _ hj split.andE₂
    (.impI ((Common.ne_of_lt strict.wk).impE Prf.hyp0.eqSymm))
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [ht]
  have neg := matEq_trans (wrap _ hh) (matNeg_congr_matEq (matEq_of_eq (below split.andE₂)))
  ipra_rw [split.andE₁] using [subst_rationalEq,subst_cell,subst_power]
  refine rationalEq_trans (matEq_at neg hj (le_refl one)) ?_
  exact rationalEq_trans (rationalEq_of_eq ((matNeg_at _ _ _ _ _ hj (le_refl one)).eqTrans
    (RationalAlgebra.negative_congr off))) ratEq_neg_zero

theorem diagonal_zero (pos : Γ ⊢[PRAAx] le one t)
    (ht : Γ ⊢[PRAAx] lt t h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] rationalEq (cell (shiftMatrix h t) j j) scalarZero := by
  refine rationalEq_trans (rationalEq_of_eq (shift_at _ hj hj)) ?_
  ipra_rcases lt_or_le (t+j) h as low | high with [pos,ht,hj]
  · ipra_rw [below low] using [subst_rationalEq,subst_cell]
    exact rationalEq_of_eq (stdCol_off _ _ _ hj low (Common.ne_of_lt (by ipra_le! with [pos])))
  exact high_zero ht hj high

theorem trace_zero (pos : Γ ⊢[PRAAx] le one t) (ht : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] matTrace (shiftMatrix h t) h ≐ scalarZero := by
  refine Prf.eqTrans ?_ (matTrace_zero h)
  refine sum_ext diagSumBody diagSumBody h _ _ ?_
  unfold termwiseEq
  ipra_enter [hj] with [pos,ht] using [term,inst2_diagSumBody,subst_cell,subst_rationalEq,
    subst_shiftMatrix,subst_zeroMat]
  exact rationalEq_trans (diagonal_zero pos ht hj) (rationalEq_of_eq
    (zeroMat_at _ _ _ _ hj hj).eqSymm)

theorem neg_trace_zero (zero : Γ ⊢[PRAAx] rationalEq (matTrace A h) scalarZero) :
    Γ ⊢[PRAAx] rationalEq (matTrace (matNeg A h h) h) scalarZero :=
  rationalEq_trans (rationalEq_of_eq (matTrace_neg _ _))
    (rationalEq_trans (rationalEq_negative_congr zero) ratEq_neg_zero)

#print axioms trace_zero
#print axioms neg_trace_zero

end LeanProofs.IPRA.Analysis.RationalNegacyclic
