import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RetainedBlocks

/-! # Whole periods inside a power-sized interval

A block of four copies and a fourth-power safety factor together
cost at most seven extra powers of any base at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.RetainedBlocks

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {b q t e k f : PTm n}

theorem fourth_cost (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*num 4) (pw b (num 7)) := by
  have low : Γ ⊢[PRAAx] le (num 4) (pw b (num 4)) := by ipra_pow_le with [hb]
  have eight : Γ ⊢[PRAAx] le (num 8) (pw b (num 3)) := by ipra_pow_le with [hb]
  have cap : Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*num 4) (pw b (num 4)*num 8) := by
    ipra_le! with [low]
  exact le_trans cap (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_left _ eight))

theorem power_room (hb : Γ ⊢[PRAAx] le two b) (hq : Γ ⊢[PRAAx] le b q)
    (hf : Γ ⊢[PRAAx] le one f) (hk : Γ ⊢[PRAAx] le (e+num 7) k)
    (ht : Γ ⊢[PRAAx] le t (pw b e)) :
    Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*(pw t f*num 4)) (pw (pw q k) f) := by
  have h : Γ ⊢[PRAAx] le (num 7+e*f) (k*f) := by
    ipra_le 𝔞 f*sl hk + 7*sl hf
  have fee := Common.mul_le_mul (fourth_cost hb) (pw_le_pw f ht)
  refine le_trans (le_congr (by ipra_ring) (by ipra_pow_eq) fee :
    Γ ⊢[PRAAx] le (((pw b (num 4)+num 3)+one)*(pw t f*num 4)) (pw b (num 7+e*f))) ?_
  exact le_trans (pw_le_pw_exp (le_trans Common.one_le_two hb) h)
    (le_congr (.eqRefl _) (by ipra_pow_eq) (pw_le_pw _ hq))

#print axioms fourth_cost
#print axioms power_room

end LeanProofs.IPRA.Analysis.RetainedBlocks
