import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameFactors
import IPRADerivations.Foundations.PowerTactics

/-! # Exact numerator of an odd frame product

The ranks run from k through k+2ρ, so their successors have average
k+ρ+1. Extending the interval two ranks at a time avoids division. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem odd_step (ρ : PTm n) :
    Γ ⊢[PRAAx] two*succ ρ+one ≐ succ (succ (two*ρ+one)) := by ipra_ring

private theorem numerator_step (P Q b k f ρ : PTm n)
    (ih : Γ ⊢[PRAAx] numProd P Q b k f ρ ≐
      pw Q (f*((two*ρ+one)*(k+ρ+one)))*pw b (f*(two*ρ+one))) :
    Γ ⊢[PRAAx] numProd P Q b k f (succ ρ) ≐
      pw Q (f*((two*succ ρ+one)*(k+succ ρ+one)))*pw b (f*(two*succ ρ+one)) := by
  unfold numProd at ih ⊢
  ipra_rw [odd_step,segment_succ,segment_succ,ih,top_at,top_at] using [subst_segment,subst_data]
  ipra_pow_eq

theorem numProd_eq (P Q b k f ρ : PTm n) :
    Γ ⊢[PRAAx] numProd P Q b k f ρ ≐
      pw Q (f*((two*ρ+one)*(k+ρ+one)))*pw b (f*(two*ρ+one)) := by
  ipra_binduct ρ using [subst_numProd]
  · unfold numProd
    ipra_rw [mul_zero two,zero_add one,segment_succ,top_at] using [subst_segment,subst_data]
    unfold segment
    ipra_rw [prod_zero] using [subst_data]
    ipra_pow_eq
  · ipra_step [ih] using [subst_numProd]
    exact numerator_step _ _ _ _ _ _ ih

#print axioms numProd_eq

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
