import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEquivariantFamily

/-! # A translation rule only on the support of the coefficients -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum matSumCellBody matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalPermutationSum (permutes subst_permutes sum_values)
open RationalSignedPairing (moved moved_at)
open RationalMatrixAverages (factors factors_sum)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalEq)
open RationalLocalInversion (scaleMat_at scaleMat_mul_left scaleMat_congr_matEq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalDivision (rationalEq_refl multiply_zero_left)

theorem zero_scale (A B m t : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat scalarZero A m t) (scaleMat scalarZero B m t) m t := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_rationalEq,subst_cell,subst_scaleMat,subst_scalarZero]
  apply rationalEq_of_eq
  refine (scaleMat_at _ _ _ _ _ _ hi hj).eqTrans ?_
  exact (multiply_zero_left _).eqTrans
    ((multiply_zero_left _).eqSymm.eqTrans (scaleMat_at _ _ _ _ _ _ hi hj).eqSymm)

theorem supported_scale {a b A B m t : PTm n}
    (eq : Γ ⊢[PRAAx] rationalEq a b)
    (h : Γ ⊢[PRAAx] rationalEq b scalarZero ⋎ matEq A B m t) :
    Γ ⊢[PRAAx] matEq (scaleMat a A m t) (scaleMat b B m t) m t := by
  refine h.orE ?_ ?_
  · refine matEq_trans (scaleMat_congr_matEq (rationalEq_trans eq.wk Prf.hyp0) (matEq_refl _ _ _)) ?_
    exact matEq_trans (zero_scale _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_symm Prf.hyp0) (matEq_refl _ _ _))
  · exact scaleMat_congr_matEq eq.wk Prf.hyp0

theorem supported_translation {X E c p : PTm 2} {M U s N i x e w z : PTm n}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (cell (Syn.shift M) (Syn.shift i) (inst2 p (var 0) (pairT (Syn.shift i) (Syn.shift z))))
        (inst2 c (var 0) (Syn.shift w)) ⋏
      (rationalEq (inst2 c (var 0) (Syn.shift w)) scalarZero ⋎
        matEq (inst2 X (inst2 p (var 0) (pairT (Syn.shift i) (Syn.shift z))) (Syn.shift x))
          (matMul (Syn.shift U) (inst2 E (var 0) (Syn.shift e)) (Syn.shift s) (Syn.shift s) (Syn.shift s))
          (Syn.shift s) (Syn.shift s)))) :
    Γ ⊢[PRAAx] translates X E c p M U s N i x e w z := by
  unfold translates corresponds
  ipra_enter [hj] using [subst_matEq,subst_matMul,subst_inst2,subst_pairT,subst_data]
  have r := h.allOpen.wk.impE hj
  refine matEq_trans (matEq_of_eq (weighted_at _ _ _ _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (matMul_congr_right _ _ _ _ (matEq_of_eq (weighted_at _ _ _ _ _ _))))
  refine matEq_trans ?_ (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))
  exact supported_scale (rationalEq_trans (rationalEq_of_eq (row_at _ _ _)) r.andE₁) r.andE₂

#print axioms supported_translation

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
