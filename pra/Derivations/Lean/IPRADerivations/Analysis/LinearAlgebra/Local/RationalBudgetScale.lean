import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLastFactor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing

/-! # A common scalar from a bound on local clearing costs

The last Smith factor of the row clearing matrix has valuation
at most its determinant valuation. Hence a single power of the
prime clears every block in a family with the same cost bound. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalLocalInversion (lastFactor_nonzero lastFactor_le smith_solve integralRect_scaleMat
  scaleMat subst_scaleMat scaleMat_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (ratio value_ratio subst_ratio)
open RationalPrimeValuationOrder (integral_divide_of_le zle_trans zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W : PTm 2} {p A R L N m k y b : PTm n}

theorem scale_of_cost (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le (clearCost p A m k) b) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) A m k) m k := by
  have hi := rowClearMat_integral p A m k hp
  have hd := rowClearMat_det_val p A m k hp
  have hz := lastFactor_nonzero hp hm hi hd.andE₁
  have ht := value_ratio p b zero hp
  refine smith_solve hp hm (matEq_refl _ _ _) hi hd.andE₁
    (integralRect_scaleMat _ _ _ _ _ hp ?_ (rowClearMat_clears _ _ _ _ hp))
  have cost : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p A m k)) (ZT.ofNat b) := by
    ipra_zle sl h
  have paid := zle_trans (lastFactor_le hp hm hi hd.andE₁) (zle_congr hd.andE₂.eqSymm ht.andE₂.eqSymm cost)
  exact integral_divide_of_le hp hz (.impI paid.wk)

theorem localBudget_scale (hp : Γ ⊢[PRAAx] prime p) (hL : Γ ⊢[PRAAx] le one L)
    (h : Γ ⊢[PRAAx] localBudget W p R L N m k y b) :
    Γ ⊢[PRAAx] localBudget W p (scaleMat (ratio p b zero) R L m) L N m k y zero := by
  unfold localBudget
  ipra_enter [hi] with [hp,hL] using [subst_prime,subst_clearCost,subst_matMul,subst_ratio,subst_scaleMat]
  have src := scale_of_cost hp hL (h.allOpen.wk.impE hi)
  have clear := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (scaleMat_mul_right _ _ _ _ _ _) src
  exact le_congr (cost_integral _ _ _ _ hp clear).eqSymm (.eqRefl _) (le_refl _)

#print axioms scale_of_cost
#print axioms localBudget_scale

end LeanProofs.IPRA.Analysis.RationalLocalClearing
