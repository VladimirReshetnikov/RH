import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledUpper

/-! # Absorbing three signed errors into one copy of the dimension -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_congr add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive eq_le)
open RationalArithmetic (add multiply)
open RationalAlgebra (multiply_add add_congr)
open RationalDivision (rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_errors {s X Y : PTm n}
    (x : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 3)) X) (natCode s))
    (y : Γ ⊢[PRAAx] rationalLE (multiply (natCode (num 3)) Y) (natCode s)) :
    Γ ⊢[PRAAx] rationalLE (add (add X Y) (add Y (natCode s))) (natCode (two*s)) := by
  have e : Γ ⊢[PRAAx] (s+s)+(s+num 3*s) ≐ num 3*(two*s) := by apply deriveNat; ipra_simps; ring
  have a := rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add _ _) (add_monotone _ _ _ _ x y)
  have b := rationalLE_congr (multiply_add _ _ _).eqSymm (natCode_add _ _)
    (add_monotone _ _ _ _ y (eq_le (rationalEq_of_eq (natCode_multiply (num 3) s))))
  apply cancel_scale (d := num 3) (by ipra_le!)
  exact rationalLE_congr (multiply_add _ _ _).eqSymm
    ((natCode_add _ _).eqTrans ((natCode_congr e).eqTrans (natCode_multiply _ _).eqSymm))
    (add_monotone _ _ _ _ a b)

#print axioms three_errors

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
