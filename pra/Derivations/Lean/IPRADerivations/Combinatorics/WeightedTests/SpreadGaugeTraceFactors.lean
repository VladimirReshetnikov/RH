import IPRADerivations.Combinatorics.WeightedTests.SpreadGaugeFactors

/-! # Trace discriminants in the three-factor estimate

Attach the trace power of each summand to its denominator.
The three powers then give the trace power of the full determinant.
Only the complementary power remains in the gauge. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {D G T z I τ C P U Q A K Z R d x den M j f Δ p q i k : PTm a}

theorem trace_factors (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hk : Γ ⊢[PRAAx] le one K)
    (hΔ : Γ ⊢[PRAAx] le one Δ) (dim : Γ ⊢[PRAAx] k ≐ p+q+i)
    (common : Γ ⊢[PRAAx] le (D*pw Δ p*P) (pw I two*C))
    (minor : Γ ⊢[PRAAx] le (pw Δ q*pw (z*d) two*Q) (U*pw x two))
    (product : Γ ⊢[PRAAx] le (C*U*A*R) (Z*(P*Q*K)))
    (full : Γ ⊢[PRAAx] le (pw (τ*den) two*Z) (pw Δ k*pw (pw M (two*j*f)*d) two*R))
    (scale : Γ ⊢[PRAAx] G*pw den two ≐ pw (pw M (two*j*f)*x*T) two) :
    Γ ⊢[PRAAx] splitBound D (pw Δ i*G) T z I τ A K := by
  have prod : Γ ⊢[PRAAx] le (C*U*A*(pw Δ k*R))
      (Z*(pw Δ p*P*(pw Δ q*Q)*(pw Δ i*K))) := by
    ipra_rw [dim]
    exact le_congr (by ipra_ring) (by ipra_pow_eq) (mul_le_mul_left (pw Δ (p+q+i)) product)
  have factors := three_factors (Common.one_le_mul _ _ (pw_one_le hΔ p) hp)
    (Common.one_le_mul _ _ (pw_one_le hΔ q) hq)
    (le_congr (mul_assoc D _ P) (.eqRefl _) common)
    (z := z) (d := d) (le_congr (by ipra_ring) (.eqRefl _) minor) prod
  have split := split_of_factors hd hi (Common.one_le_mul _ _ (pw_one_le hΔ k) hr)
    (Common.one_le_mul _ _ (pw_one_le hΔ i) hk) factors
    (le_congr (.eqRefl _) (by ipra_ring) full) scale
  exact .andI hk (le_congr (.eqRefl _) (by ipra_ring) split.andE₂)

#print axioms trace_factors

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
