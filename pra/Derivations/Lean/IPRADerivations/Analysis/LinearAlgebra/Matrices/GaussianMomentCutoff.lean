import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMomentApproximation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalMomentBudgets

/-! # Paying for a cutoff in a Gaussian second moment

The cut family has a main and a mixed contribution. Keep the
stronger exponents on all three terms until the final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (add multiply)
open RationalEnergyComparison (moment_budgets moment_price relax_upper)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {X Y : PTm 2} {s N x y m ℓ b V A M L P t : PTm n}

theorem cutoff_moment (hb : Γ ⊢[PRAAx] le two b) (wide : Γ ⊢[PRAAx] le (num 40) m)
    (hℓ : Γ ⊢[PRAAx] le one ℓ) (hv : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] le M (b*pw ℓ two))
    (price : Γ ⊢[PRAAx] le (pw (pw b (num 5)) m*A) (pw M m*(V*t)))
    (split : Γ ⊢[PRAAx] rationalLE (secondMoment Y s N y) (add L P))
    (main : Γ ⊢[PRAAx] rationalLE (multiply (natCode (V*pw ℓ (two*m))) L)
      (natCode (pw b (two*m)*A)))
    (pairs : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b m)) P) (natCode t))
    (gap : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 40)))
      (secondMoment (differences X Y) s N (differenceData s x y))) (natCode t)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) (secondMoment X s N x))
      (natCode t) := by
  have pos := le_trans Common.one_le_two hb
  have raw := moment_price pos hℓ hv hm price main
  have room : Γ ⊢[PRAAx] le (pw b (num 30)*num 6) (pw b (num 40)) := by
    have six : Γ ⊢[PRAAx] le (num 6) (pw b (num 3)) :=
      le_trans (by ipra_pow_le) (pw_le_pw _ hb)
    exact le_trans (mul_le_mul_left _ six) (by ipra_pow_le with [pos])
  refine moment_budgets (pw_one_le pos _) ?_ (secondMoment_via_difference X Y s N x y) split
    (relax_upper (pw_one_le pos _) ?_ raw)
    (relax_upper (pw_one_le pos _) (pw_le_pw_exp pos wide) pairs) gap
  · exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right t room)
  exact pw_le_pw_exp pos (by ipra_le! with [wide])

#print axioms cutoff_moment

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
