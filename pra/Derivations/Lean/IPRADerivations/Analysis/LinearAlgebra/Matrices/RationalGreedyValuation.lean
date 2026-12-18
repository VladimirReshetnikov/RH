import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalReadoutValuation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricLeftInverse

/-! # A single scalar clearing the measured greedy basis

An integral action transports the bound on the input columns to
all their translates. Apply the greedy clearing theorem to the
scaled measurement at zero cost. This avoids charging the scalar
once per translate. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalDivision (rationalEq_refl)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody greedyBasis greedyRank)
open RationalIndependentColumns (metric_left)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq
  subst_scaleMat unimodular_of_det_val_zero)
open RationalMatrixAlgebra
open RationalPrimeValuation (value value_multiply)
open RationalArithmetic (multiply)
open RationalMatrixValuation (optimalScale optimalScale_value integral_optimalScale prefix_minimal)
open RationalPrimeValuationOrder (zle_congr)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U D : PTm 2}
variable {p R A L m N y z k r b G : PTm n}

theorem integral_of_cost_zero (hp : Γ ⊢[PRAAx] prime p)
    (wf : Γ ⊢[PRAAx] wellFormedRect A m k) (h : Γ ⊢[PRAAx] clearCost p A m k ≐ zero) :
    Γ ⊢[PRAAx] integralRect p A m k := by
  have d := rowClearMat_det_val p A m k hp
  have e := d.andE₂.eqTrans (congrAdd h (.eqRefl _))
  have i := (unimodular_of_det_val_zero p _ m hp (rowClearMat_integral p A m k hp) d.andE₁ e).andE₂
  have eq := matEq_trans (matEq_symm (matMul_id_left A m k))
    (matEq_trans (matMul_congr_left A m m k (matEq_symm i.andE₂.andE₂)) (matMul_assoc _ _ _ _ _ _ _))
  exact integralRect_congr_matEq _ _ _ _ _ hp wf eq
    (integralRect_matMul _ _ _ _ _ _ hp i.andE₁ (rowClearMat_clears _ _ _ _ hp))

theorem integral_product_prefix (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] integralRect p (matMul R A L m k) L k) :
    Γ ⊢[PRAAx] integralRect p (matMul R A L m r) L r := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hr,h] using [subst_matMul,subst_integralRect,subst_cell,subst_integral]
  have hj' := le_trans hj hr
  refine integral_congr (.eqRefl _) ?_ (integralRect_at h hi hj')
  exact (matMul_cell _ _ _ _ _ _ _ hi hj').eqTrans (matMul_cell _ _ _ _ _ _ _ hi hj).eqSymm

theorem integralTranslates_scale (b : PTm n)
    (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z) :
    Γ ⊢[PRAAx] integralTranslates U D p (scaleMat b R L m) L m N y z := by
  unfold integralTranslates
  ipra_enter [hi] using [subst_matMul,subst_scaleMat]
  ipra_scope i sh Δ
  have act := h.allOpen.wk.impE hi
  exact .andI (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl (sh b)) act.andE₁)
      (matEq_symm (scaleMat_mul_left _ _ _ _ _ _)))) act.andE₂

theorem greedy_integral (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z)
    (src : Γ ⊢[PRAAx] integralRect p (matMul R A L m k) L k) :
    let x := greedy199Param G zero A m k y
    let W := greedyBasis (translateBlockBody U) G N m k x j
    let r := greedyRank (translateBlockBody U) G N m k x j
    Γ ⊢[PRAAx] fullColumns W m r ⋏ integralRect p (matMul R W L m r) L r := by
  have low := le_congr (cost_integral p _ _ _ hp src).eqSymm (.eqRefl zero) (le_refl zero)
  have localTests := localBudget_intertwine (G := G) hp h low
  have rank := greedy_cost _ _ _ _ _ _ _ _ _ _ j hp hs hv hN localTests
  have bound := le_congr (.eqRefl _) (mul_zero _) rank.andE₂
  exact .andI (full_of_left_inverse (metric_left _ _ _ _ hs rank.andE₁))
    (integral_of_cost_zero hp (wellFormedRect_matMul _ _ _ _ _) (le_antisymm bound (zero_le _)))

theorem greedy_scaled (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z)
    (src : Γ ⊢[PRAAx] integralRect p (scaleMat b (matMul R A L m k) L k) L k) :
    let x := greedy199Param G zero A m k y
    let W := greedyBasis (translateBlockBody U) G N m k x j
    let r := greedyRank (translateBlockBody U) G N m k x j
    Γ ⊢[PRAAx] fullColumns W m r ⋏ integralRect p (matMul (scaleMat b R L m) W L m r) L r :=
  greedy_integral j hp hs hv hN (integralTranslates_scale b h)
    (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (scaleMat_mul_right _ _ _ _ _ _) src)

theorem scaled_prefix_le {J q : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (hk : Γ ⊢[PRAAx] le one r) (hr : Γ ⊢[PRAAx] le r k)
    (h : Γ ⊢[PRAAx] fullColumns A m k)
    (hq : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero q)
    (hb : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero b)
    (cost : Γ ⊢[PRAAx] integralRect p (scaleMat q J m L) m L)
    (src : Γ ⊢[PRAAx] integralRect p (matMul (scaleMat b R L m) A L m k) L k) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p A m r)) (value p q + value p b) := by
  have v := value_multiply p q b hp hq hb
  refine zle_congr (ZT.derive rfl) v.andE₂ (prefix_minimal hp hk hr h v.andE₁ ?_)
  have image := integralRect_matMul _ _ _ _ _ _ hp cost (integral_product_prefix hr src)
  have eq := matEq_trans (matEq_symm (matMul_assoc (scaleMat q J m L) (scaleMat b R L m) A m L m r))
    (matEq_trans (matMul_congr_left A m m r (RationalActionScale.scale_product _ _ _ _ _ _ _))
      (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
        (scaleMat_congr_matEq (rationalEq_refl (multiply q b))
          (matEq_trans (matMul_congr_left A m m r inv) (matMul_id_left A m r)))))
  exact integralRect_congr_matEq _ _ _ _ _ hp (RationalLocalInversion.wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm eq) image

theorem greedy_prefix_le {J : PTm n} (j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hs : Γ ⊢[PRAAx] symmetric G m) (hv : Γ ⊢[PRAAx] positivePivots G m)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z)
    (inv : Γ ⊢[PRAAx] matEq (matMul J R m L m) (identityMat m) m m)
    (hk : Γ ⊢[PRAAx] le one r) :
    let x := greedy199Param G zero A m k y
    let W := greedyBasis (translateBlockBody U) G N m k x j
    (Γ ⊢[PRAAx] le r (greedyRank (translateBlockBody U) G N m k x j)) →
    (Γ ⊢[PRAAx] le r m ⋏ zle (value p (optimalScale p W m r))
      (value p (optimalScale p J m L) + value p (optimalScale p (matMul R A L m k) L k))) := by
  intro x W hr
  have src := greedy_scaled j hp hs hv hN h (integral_optimalScale (matMul R A L m k) L k hp)
  refine .andI (le_trans hr (RationalLocalLattice.width_le src.andE₁)) ?_
  exact scaled_prefix_le hp inv hk hr src.andE₁ (optimalScale_value _ _ _ hp).andE₁
    (optimalScale_value _ _ _ hp).andE₁ (integral_optimalScale _ _ _ hp) src.andE₂

#print axioms scaled_prefix_le
#print axioms greedy_prefix_le
#print axioms integral_of_cost_zero
#print axioms integral_product_prefix
#print axioms integralTranslates_scale
#print axioms greedy_integral
#print axioms greedy_scaled

end LeanProofs.IPRA.Analysis.RationalLocalClearing
