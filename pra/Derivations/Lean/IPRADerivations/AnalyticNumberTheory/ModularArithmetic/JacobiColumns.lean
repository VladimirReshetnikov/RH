import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiWeightedKernel
import IPRADerivations.Foundations.SumTwoEdges

/-! # Summing the weighted Jacobi kernel by columns

Columns zero and one give the power sums of exponents j+1 and j.
On every other column multiplication by the slope permutes the row
indices and exposes the two factors of the Jacobi product. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Foundations.SumTwoEdges (edges)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem column_product (f : PTm 2) (j z : PTm n) {q s : PTm n}
    (hq : Γ ⊢[PRAAx] prime q) (hs : Γ ⊢[PRAAx] le two s) (small : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] inst2 (pB (matrix f)) s (pairT q (data q j z)) ≐
      inst2 (pB (factors f)) s (pairT q (data q j z)) := by
  refine (pB_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (pB_at _ _ _ _).eqSymm)
  refine NaturalAffinePermutation.sum_eq_of_affine _ _ q zero (slope q s) _ _
    (le_trans Common.one_le_two hq.andE₁) (slope_unit hq hs small) ?_
  ipra_enter [_ha] with [hq,hs,small] using [Fermat.subst_prime,subst_slope,subst_pairT,subst_data]
  refine (congrInst2 _ (rem_of_eq (zero_add _)) (.eqRefl _)).eqTrans ?_
  refine (column_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (product_at _ _ _ _ _ _).eqSymm)
  exact congrInst2 f (factor _ _ hq hs small) (.eqRefl _)

theorem columns (f : PTm 2) (j z : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] prime q) :
    Γ ⊢[PRAAx] ap2 (sumF (pB (matrix f))) q (pairT q (data q j z)) ≐
      powerTotal f q (succ j) z + powerTotal f q j z + productTotal f q j z := by
  refine (edges _ _ hq.andE₁).eqTrans (congrAdd (congrAdd ?_ ?_) ?_)
  · refine (pB_at _ _ _ _).eqTrans ?_
    unfold powerTotal
    ipra_sum_congr [_hr] using [subst_pairT,subst_data]
    refine (column_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (powers_at _ _ _ _ _).eqSymm)
    exact congrInst2 f (rem_of_eq (zero_column _ _ _)) (.eqRefl _)
  · refine (pB_at _ _ _ _).eqTrans ?_
    unfold powerTotal
    ipra_sum_congr [_hr] with [hq] using [Fermat.subst_prime,subst_pairT,subst_data]
    refine (column_at _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (powers_at _ _ _ _ _).eqSymm)
    exact congrInst2 f (one_column _ _ hq) (.eqRefl _)
  · unfold productTotal
    ipra_sum_congr [hi] with [hq] using [Fermat.subst_prime,subst_pairT,subst_data,inst2_shiftBody,two]
    have upper := le_congr (.eqRefl _) (prime_eq_succ_succ hq).eqSymm
      (Common.succ_le_succ (Common.succ_le_succ hi))
    exact column_product f _ _ hq (Common.succ_le_succ (Common.one_le_succ _)) upper

#print axioms columns

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
