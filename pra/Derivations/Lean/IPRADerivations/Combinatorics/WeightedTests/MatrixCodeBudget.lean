import IPRADerivations.Foundations.PowerTactics

/-! # Counting square matrix tables against a cubic exponent

At f places a d by d matrix with M possible values per entry
has at most M^(d²f) codes. If M ≤ b^a and d ≤ c k, a cubic
exponent in k pays for this count and a further factor b^r. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.MatrixCodeBudget

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a c d f k r b M : PTm n}

theorem exponent (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le one k)
    (hd : Γ ⊢[PRAAx] le d (c*k)) (room : Γ ⊢[PRAAx] le (a*(c*c)+r) k) :
    Γ ⊢[PRAAx] le (r+a*(d*d*f)) (pw k (num 3)*f) := by
  have cube : Γ ⊢[PRAAx] pw k (num 3) ≐ k*k*k := by ipra_pow_eq
  have square := Common.mul_le_mul hd hd
  have scale := Common.one_le_mul _ _ (Common.one_le_mul _ _ hk hk) hf
  ipra_rw [cube]
  ipra_le 𝔞 r*sl scale + 𝔞 a*𝔞 f*sl square + 𝔞 k*𝔞 k*𝔞 f*sl room

theorem matrix_codes (hb : Γ ⊢[PRAAx] le one b) (hf : Γ ⊢[PRAAx] le one f)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] le d (c*k))
    (hm : Γ ⊢[PRAAx] le M (pw b a)) (room : Γ ⊢[PRAAx] le (a*(c*c)+r) k) :
    Γ ⊢[PRAAx] le (pw b r * pw M (d*d*f)) (pw b (pw k (num 3)*f)) := by
  refine le_trans (mul_le_mul_left _ (pw_le_pw _ hm)) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp hb (exponent hf hk hd room))

#print axioms matrix_codes

end LeanProofs.IPRA.Combinatorics.WeightedTests.MatrixCodeBudget
