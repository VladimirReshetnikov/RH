import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicSensitivity
import IPRADerivations.Combinatorics.FactorialGrowth

/-! # Uniform characteristic sensitivity up to a given dimension -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianCharacteristicSensitivity

open_ipra
open LeanProofs.IPRA.Combinatorics.FactorialGrowth (fact_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sensitivity_mono {r v : PTm n} (B : PTm n) (h : Γ ⊢[PRAAx] le r v) :
    Γ ⊢[PRAAx] le (sensitivity r B) (sensitivity v B) := by
  have predecessor (k : PTm n) : Γ ⊢[PRAAx] monus k one ≐ pred k :=
    (monus_succ k zero).eqTrans (congrPred (monus_zero k))
  have hp := le_congr (predecessor r) (predecessor v)
    (Order.monus_le_of_le_add (le_trans h (Common.le_add_monus v one)))
  exact Common.mul_le_mul
    (Common.mul_le_mul (Common.mul_le_mul (pw_le_pw_exp Common.one_le_two h) (fact_mono h)) h)
    (pw_le_pw_exp (le_add_left _ _) hp)

#print axioms sensitivity_mono

end LeanProofs.IPRA.Analysis.GaussianCharacteristicSensitivity
