import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Foundations.ExponentOrder

/-! # Corank and squared discriminant bounds for a pair of bounded gauges

The common denominator T cancels from the two gauge estimates.
Each unit of link corank then costs at least 18 powers of the base
per place. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra
open LeanProofs.IPRA.Foundations.ExponentOrder (exponent_le)

variable {k : ℕ} {Γ : List (Fm PTm k)}
variable {b n f M D T G F i j : PTm k}

theorem discriminant_gain (hb : Γ ⊢[PRAAx] le two b)
    (hm : Γ ⊢[PRAAx] le (pw b (num 19)) M) (ht : Γ ⊢[PRAAx] le one T)
    (hG : Γ ⊢[PRAAx] le G (pw (pw b (pw n (num 3)*f)*T) two))
    (hF : Γ ⊢[PRAAx] le F (pw (pw b (pw n (num 3)*f)*T) two))
    (gain : Γ ⊢[PRAAx] le (pw (D*(pw M (i*f)*T*(pw M (i*f)*T))) two)
      (pw (pw two (i*f)) (num 4)*(G*F))) :
    Γ ⊢[PRAAx] le (D*pw (pw b (num 18*i*f)) two) (pw (pw b (pw n (num 3)*f)) two) := by
  have step : Γ ⊢[PRAAx] le (two*pw b (num 18)) M :=
    le_trans (le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ hb)) hm
  have low := mul_le_mul_left (pw (D*T*T) two) (pw_le_pw (i*f*num 4) step)
  have high := le_trans gain (mul_le_mul_left _ (Common.mul_le_mul hG hF))
  apply PowerTactics.pt_le_of_pw_le_pw Common.one_le_two
  apply Common.mul_cancel_le (pw_one_le ht (num 4))
  apply Common.mul_cancel_le (pw_one_le Common.one_le_two (i*f*num 4))
  exact le_trans (le_congr (by ipra_pow_eq) (by ipra_pow_eq) low)
    (le_congr (.eqRefl _) (by ipra_pow_eq) high)

theorem corank_bound (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le two n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le (pw b (num 19)) M)
    (hd : Γ ⊢[PRAAx] le one D) (ht : Γ ⊢[PRAAx] le one T)
    (hG : Γ ⊢[PRAAx] le G (pw (pw b (pw n (num 3)*f)*T) two))
    (hF : Γ ⊢[PRAAx] le F (pw (pw b (pw n (num 3)*f)*T) two))
    (gain : Γ ⊢[PRAAx] le (pw (D*(pw M (i*f)*T*(pw M (i*f)*T))) two)
      (pw (pw two (i*f)) (num 4)*(G*F)))
    (hj : Γ ⊢[PRAAx] le j (i+one)) :
    Γ ⊢[PRAAx] le j (pw n (num 3)) ⋏ le D (pw (pw b (pw n (num 3)*f)) two) := by
  have both := discriminant_gain hb hm ht hG hF gain
  refine .andI ?_ (le_trans (PowerTactics.pt_mul_le_mul_left_one D
    (pw_one_le (pw_one_le (le_trans Common.one_le_two hb) _) _)) both)
  have power := PowerTactics.pt_le_of_pw_le_pw Common.one_le_two
    (le_trans (PowerTactics.pt_mul_le_mul_right_one _ hd) both)
  have expo := exponent_le hb power
  have rank := Common.mul_cancel_le hf (le_congr (mul_comm _ _) (mul_comm _ _) expo)
  have cube := le_trans hn (le_base_pw (show Γ ⊢[PRAAx] le one (num 3) by ipra_le!))
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le! with [hj,rank,cube]

#print axioms discriminant_gain
#print axioms corank_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
