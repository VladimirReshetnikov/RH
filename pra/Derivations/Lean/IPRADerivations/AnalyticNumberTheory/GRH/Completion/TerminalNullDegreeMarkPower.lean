import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullDegreeMarkConvolution

/-! Powers of marked buffers preserve regular support with no restriction
on the exponent. Terms above the cutoff cannot re-enter a retained block. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalPolynomialPowers (powerPrefix subst_prefix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem support_power_step (P H d U K j : PTm n)
    (h : Γ ⊢[PRAAx] support P H d U) (hj : Γ ⊢[PRAAx] lt j K)
    (prev : Γ ⊢[PRAAx] support (powerPrefix P H K j) (j*H) d U) :
    Γ ⊢[PRAAx] support (powerPrefix P H K (succ j)) (succ j*H) d U := by
  have width : Γ ⊢[PRAAx] succ j*H ≐ j*H+H := by ipra_ring
  ipra_rw [GaussianRationalPolynomialPowers.prefix_succ P H K j hj,width] using [subst_support]
  exact support_product _ _ _ _ _ _ prev h

theorem support_power_prefix (P H d U K j : PTm n)
    (h : Γ ⊢[PRAAx] support P H d U) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] support (powerPrefix P H K j) (j*H) d U := by
  ipra_binduct_upto j using [subst_support,subst_prefix]
  · ipra_rw [GaussianRationalPolynomialPowers.prefix_zero P H K,zero_mul H] using [subst_support]
    exact support_constant _ _ _
  · ipra_step [ih,hi] with [h,hj] using [subst_support,subst_prefix]
    exact support_power_step _ _ _ _ _ _ h (le_trans hi hj) ih

theorem support_power (P H d U K : PTm n) (h : Γ ⊢[PRAAx] support P H d U) :
    Γ ⊢[PRAAx] support (powerPrefix P H K K) (K*H) d U :=
  support_power_prefix _ _ _ _ _ _ h (le_refl _)

theorem support_order (P A H J d U k : PTm n)
    (hp : Γ ⊢[PRAAx] support P H d U) (ha : Γ ⊢[PRAAx] support A J d U) :
    Γ ⊢[PRAAx] support (GaussianRationalPolynomialProduct.product P (powerPrefix A J k k) H (k*J))
      (H+k*J) d U :=
  support_product _ _ _ _ _ _ hp (support_power _ _ _ _ _ ha)

#print axioms support_power_step
#print axioms support_power_prefix
#print axioms support_power
#print axioms support_order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.DegreeMark
