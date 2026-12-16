import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeParameters
import IPRADerivations.Foundations.DemandClosure

/-! # Computing a squared gauge at a common denominator

Use the larger of the term discriminant and the level-weighted
minor. The multiplier w can be the opposite row index or any
further multiple of it. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra
open LeanProofs.IPRA.Foundations.DemandClosure (maximum subst_maximum maximum_le)

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {b M N n f j T den w c d : PTm a}

def peak (N f c d : PTm a) := maximum c (pw N f*d)
def squared (M j f x w : PTm a) := pw (pw M (two*j*f)*x*w) two

ipra_subst peak [subst_maximum]
ipra_subst squared

theorem peak_bound (N f : PTm a) {B : PTm a}
    (hc : Γ ⊢[PRAAx] le c B) (hd : Γ ⊢[PRAAx] le d B) :
    Γ ⊢[PRAAx] le (peak N f c d) B ⋎ le (peak N f c d) (pw N f*B) := by
  have bound := mul_le_mul_left (pw N f) hd
  ipra_rcases le_total B (pw N f*B) as h | h with [hc,bound]
  · exact .orI₂ (maximum_le (le_trans hc h) bound)
  exact .orI₁ (maximum_le hc (le_trans bound h))

theorem squared_scale (M j f x : PTm a) (h : Γ ⊢[PRAAx] T ≐ den*w) :
    Γ ⊢[PRAAx] squared M j f x w*pw den two ≐ pw (pw M (two*j*f)*x*T) two := by
  unfold squared
  ipra_rw [h]
  ipra_pow_eq

theorem local_of_norms (M N : PTm a)
    (hj : Γ ⊢[PRAAx] le j n) (hi : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le c (pw b (num 270*pw n two*f)))
    (hd : Γ ⊢[PRAAx] le d (pw b (num 270*pw n two*f)))
    (h : Γ ⊢[PRAAx] T ≐ den*w) :
    Γ ⊢[PRAAx] localGauge b M N n f T (squared M j f (peak N f c d) w) j den (peak N f c d) :=
  .andI hj (.andI hi (.andI (peak_bound N f hc hd)
    (le_congr (.eqRefl _) (squared_scale M j f _ h) (le_refl _))))

#print axioms local_of_norms

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
