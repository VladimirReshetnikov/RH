import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAverageAllowance
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # Combining upper estimates for a second moment

Allow independent budgets for the two parts of an approximant and
for the error of approximation. The summands may be signed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_add natCode_nonnegative
  add_monotone)
open RationalAlgebra (multiply_add)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply multiply_monotone)
open RationalNaturalProducts (multiply_interchange)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y L P E a b c t D d k : PTm n}

theorem scaled_add_upper
    (x : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) X) (natCode a))
    (y : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) Y) (natCode b)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (add X Y)) (natCode (a+b)) :=
  rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add _ _) (add_monotone _ _ _ _ x y)

theorem moment_budgets (pos : Γ ⊢[PRAAx] le one D)
    (room : Γ ⊢[PRAAx] le (d*(k*((a+b)+c))) (D*t))
    (comparison : Γ ⊢[PRAAx] rationalLE X (multiply (natCode k) (add Y E)))
    (split : Γ ⊢[PRAAx] rationalLE Y (add L P))
    (first : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) L) (natCode a))
    (second : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) P) (natCode b))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) E) (natCode c)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) X) (natCode t) := by
  have raw := transitive (multiply_monotone _ _ _ (natCode_nonnegative D) split)
    (scaled_add_upper first second)
  have joint := multiply_monotone _ _ _ (natCode_nonnegative k) (scaled_add_upper raw error)
  refine rescale_upper pos room (transitive (multiply_monotone _ _ _ (natCode_nonnegative D)
    comparison) ?_)
  exact rationalLE_congr (multiply_interchange _ _ _) (natCode_multiply _ _) joint

#print axioms scaled_add_upper
#print axioms moment_budgets
variable {M m ℓ V A : PTm n}

/-- The level M costs at most one extra factor b compared with ℓ².
The five powers saved on A then pay two powers per coordinate
and leave two more per coordinate on X. -/
theorem moment_price (hb : Γ ⊢[PRAAx] le one b)
    (hℓ : Γ ⊢[PRAAx] le one ℓ) (hv : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] le M (b*pw ℓ two))
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m*A) (pw M m*(V*t)))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (V*pw ℓ (two*m))) X)
      (natCode (pw b (two*m)*A))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (two*m))) X) (natCode t) := by
  refine rescale_upper (Common.one_le_mul _ _ hv (pw_one_le hℓ _)) ?_ bound
  apply Common.mul_cancel_le (pw_one_le hb m)
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (le_trans price (mul_le_mul_right _ (pw_le_pw m hm)))

#print axioms moment_price

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
