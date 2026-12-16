import IPRADerivations.Combinatorics.WeightedTests.SpreadPreimagePowers
import IPRADerivations.Foundations.PowerTactics

/-! # The six factors in the count of frames over a lattice

After collecting powers of the base, the constant part costs at
most 642 n⁶ per place and the label-dependent part at most 2 j n⁶. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.FrameList

open_ipra

variable {q : ℕ} {Γ : List (Fm PTm q)}

def capacity (b n j f : PTm q) :=
  let X := pw b (two * pw n (num 3) * f)
  pw b (two*f) * (pw b (num 270 * pw n (num 3) * f) *
    (pw X n * (pw X (j*n) * (pw b (num 366 * pw n (num 4) * f) * pw X (n*n)))))

ipra_subst capacity

theorem capacity_le (j f : PTm q) {b n : PTm q}
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] le (capacity b n j f) (pw b (frameExponent n j f)) := by
  have cube : Γ ⊢[PRAAx] le (pw n (num 3)) (pw n (num 6)) := pw_le_pw_exp hn (by ipra_le!)
  have fourth : Γ ⊢[PRAAx] le (pw n (num 4)) (pw n (num 6)) := pw_le_pw_exp hn (by ipra_le!)
  have fifth : Γ ⊢[PRAAx] le (pw n (num 5)) (pw n (num 6)) := pw_le_pw_exp hn (by ipra_le!)
  have ex : Γ ⊢[PRAAx] le
      (two + num 270*pw n (num 3) + num 368*pw n (num 4) + two*j*pw n (num 4) + two*pw n (num 5))
      (num 2000 * pw n (num 6) * (j+one)) := by
    ipra_le! with [cube,fourth,fifth,pw_one_le hn (num 6),mul_le_mul_left j fourth]
  have e4 : Γ ⊢[PRAAx] pw n (num 4) ≐ pw n (num 3)*n := pw_succ n (num 3)
  have e5 : Γ ⊢[PRAAx] pw n (num 5) ≐ pw n (num 4)*n := pw_succ n (num 4)
  dsimp only [capacity,frameExponent]
  exact le_congr (by ipra_pow_eq with [e4,e5]) (.eqRefl _) (pw_le_pw_exp hb (mul_le_mul_right f ex))

#print axioms capacity_le

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.FrameList
