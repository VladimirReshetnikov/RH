import IPRADerivations.Foundations.PowerTactics

/-! # Fitting the frame codes into a fourth power of the available scale -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {m : ℕ} {Γ : List (Fm PTm m)}
variable {b n ρ k e f : PTm m}

theorem frame_space (hb : Γ ⊢[PRAAx] le one b) (hρ : Γ ⊢[PRAAx] le ρ n)
    (hk : Γ ⊢[PRAAx] le (num 48*pw n (num 4)) k)
    (he : Γ ⊢[PRAAx] le e (two*f*n*ρ)) :
    Γ ⊢[PRAAx] le (pw (pw (pw b (num 6*pw n two)) e) (num 4)) (pw b (k*f)) := by
  have size := le_trans he (mul_le_mul_left (two*f*n) hρ)
  have bound : Γ ⊢[PRAAx] le (num 6*pw n two*e*num 4) (k*f) := by
    refine le_trans (mul_le_mul_right (num 4) (mul_le_mul_left (num 6*pw n two) size)) ?_
    exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_right f hk)
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp hb bound)

#print axioms frame_space

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
