import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenProducts

/-! # Exact denominator of an odd frame product

The factorials remain in a single product over all ranks. The power
of P uses the same exponent as Q in the numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadBesselFactorials
  (series body body_at subst_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem series_succ (k s : PTm n) :
    Γ ⊢[PRAAx] series k (succ s) ≐ series k s*fact (k+s) :=
  (prod_succ body s k).eqTrans (congrMul (.eqRefl _) (body_at k s))

private theorem denominator_step (P Q b k f ρ : PTm n)
    (ih : Γ ⊢[PRAAx] denProd P Q b k f ρ ≐
      pw P (f*((two*ρ+one)*(k+ρ+one)))*pw (series k (two*ρ+one)) f) :
    Γ ⊢[PRAAx] denProd P Q b k f (succ ρ) ≐
      pw P (f*((two*succ ρ+one)*(k+succ ρ+one)))*pw (series k (two*succ ρ+one)) f := by
  unfold denProd at ih ⊢
  ipra_rw [odd_step,segment_succ,segment_succ,ih,bottom_at,bottom_at,series_succ,series_succ]
    using [subst_segment,subst_data,subst_series,fact]
  ipra_pow_eq

theorem denProd_eq (P Q b k f ρ : PTm n) :
    Γ ⊢[PRAAx] denProd P Q b k f ρ ≐
      pw P (f*((two*ρ+one)*(k+ρ+one)))*pw (series k (two*ρ+one)) f := by
  ipra_binduct ρ using [subst_denProd,subst_series]
  · unfold denProd
    ipra_rw [mul_zero two,zero_add one,segment_succ,bottom_at,series_succ]
      using [subst_segment,subst_data,subst_series,fact]
    unfold segment series
    ipra_rw [prod_zero,prod_zero] using [subst_data,fact]
    ipra_pow_eq
  · ipra_step [ih] using [subst_denProd,subst_series]
    exact denominator_step _ _ _ _ _ _ ih

#print axioms denProd_eq

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
