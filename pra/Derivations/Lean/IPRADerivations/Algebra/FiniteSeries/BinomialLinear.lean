import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution

/-! # Linearity of binomial convolution in the first argument

Only input identities through the selected degree are needed.
The final formula moves a constant coefficient through the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_add (f g u h : PTm 2) (q F R S x y z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ coeffAdd (Syn.shift q) (Syn.shift F)
        (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] binomialConvolution u h q F R S z w m ≐
      coeffAdd q F (binomialConvolution f h q F R S x w m) (binomialConvolution g h q F R S y w m) := by
  unfold binomialConvolution
  refine fold_add _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [binomial_cross_at u h,binomial_cross_at f h,binomial_cross_at g h,hs.allOpen.wk.impE hi]
    using [subst_coeffMul,subst_coeffAdd,subst_coeffScale]
  exact (scalar_right_congr _ _ _ (add_mul_vec _ _ _ _ _ _ _ hq)).eqTrans (scalar_sum_vec _ _ _ _ _ hq)

theorem binomial_scale (f u h : PTm 2) (q F R S a x z w m : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ coeffScale (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] binomialConvolution u h q F R S z w m ≐ coeffScale q F a (binomialConvolution f h q F R S x w m) := by
  unfold binomialConvolution
  refine .eqSymm (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] with [hq] using [subst_crossData]
  ipra_rw [binomial_cross_at u h,binomial_cross_at f h,hs.allOpen.wk.impE hi,coeff_scalar_left _ _ _ _ _ _ _ hq]
    using [subst_coeffMul,subst_coeffScale]
  refine (scale_mul _ _ _ _ _ hq).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ hq).eqSymm)
  ipra_rw [mul_comm] using [subst_coeffScale]

theorem binomial_action (f u h : PTm 2) (q F R S a x z w m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hs : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ m)) ⟶
      inst2 u (var 0) (Syn.shift z) ≐ coeffMul (Syn.shift q) (Syn.shift F)
        (Syn.shift R) (Syn.shift S) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] binomialConvolution u h q F R S z w m ≐
      coeffMul q F R S a (binomialConvolution f h q F R S x w m) := by
  have pos := le_trans Common.one_le_two hq
  unfold binomialConvolution
  refine .eqSymm (fold_product _ _ _ _ _ _ _ _ _ _ pos ?_)
  ipra_enter [hi] with [hq,hF,hR,pos] using [subst_crossData,pw]
  ipra_rw [binomial_cross_at u h,binomial_cross_at f h,hs.allOpen.wk.impE hi]
    using [subst_coeffMul,subst_coeffScale]
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans
    (scalar_right_congr _ _ _ (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm)

#print axioms binomial_add
#print axioms binomial_scale
#print axioms binomial_action

end LeanProofs.IPRA.Algebra.FiniteSeries
