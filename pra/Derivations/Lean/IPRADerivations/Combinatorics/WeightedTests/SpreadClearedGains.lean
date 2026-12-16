import IPRADerivations.Foundations.EvenDifference
import IPRADerivations.Combinatorics.WeightedTests.SpreadLocalBudgets

/-! # Gains and moments with cleared denominators

D is the squared discriminant. The two squared gauges G and F
include a common denominator T squared. At even k one can work
with their half powers and pass T^k into the gain and the moment. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra
open LeanProofs.IPRA.Foundations.EvenDifference (pow_half_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {k D e R T G F : PTm n}

theorem cleared_gain (hk : Γ ⊢[PRAAx] k ≐ two * quo k two)
    (gain : Γ ⊢[PRAAx] le (pw (D * (e*T * (e*T))) two) (pw R (num 4) * (G*F))) :
    let d := pw D (quo k two)
    let a := pw e k * pw T k
    Γ ⊢[PRAAx] le (d*a*(d*a)) (pw R k * pw R k * (pw G (quo k two) * pw F (quo k two))) := by
  intro d a
  unfold d a
  have h := pw_le_pw (quo k two) gain
  have hd := pow_half_square e hk
  have ht := pow_half_square T hk
  have hr := pow_half_square R hk
  ipra_rw [← hd,← ht,← hr]
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) h

namespace Rates

variable {b m M j i W I v A : PTm n}

theorem same_cleared (v W A e : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] le j one) :
    Γ ⊢[PRAAx] sameAt e v (W*A) j one (e*T) (W*A*T) v :=
  sameAt_intro (.eqRefl _) hj hT (.eqRefl _) (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

theorem low_cleared (b m M W I : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hj : Γ ⊢[PRAAx] j ≐ zero) :
    Γ ⊢[PRAAx] mixedAt b m M j one T (W*I*T) (pw (pw b m) (num 4) * (W*I)) :=
  mixedAt_low hj (.eqRefl _) hT (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))

theorem growing_cleared (W : PTm n) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] le one i) (hj : Γ ⊢[PRAAx] le j (i+one))
    (ratio : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m * A) (pw M m * (v*I))) :
    Γ ⊢[PRAAx] mixedAt b m M j (pw (pw two m) i) (pw (pw M m) i * T)
      (W*A*T) (v * (W*I)) := by
  refine mixedAt_growing hi hj (.eqRefl _) hT (.eqRefl _) ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (W*T) ratio)

#print axioms cleared_gain
#print axioms same_cleared
#print axioms low_cleared
#print axioms growing_cleared

end Rates
end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
