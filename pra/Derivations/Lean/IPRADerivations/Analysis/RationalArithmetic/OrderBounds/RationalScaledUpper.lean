import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower

/-! # Changing the scale and budget in an upper bound -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative natCode_order)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The tested quantity can have either sign. Only the budget must be nonnegative. -/
theorem rescale_upper {d c s t X : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le (c*s) (d*t))
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) X) (natCode s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode c) X) (natCode t) := by
  let C := natCode c
  let D := natCode d
  have swap : Γ ⊢[PRAAx] multiply C (multiply D X) ≐ multiply D (multiply C X) :=
    (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative C D) (.eqRefl X)).eqTrans (multiply_associative _ _ _))
  apply cancel_scale hd
  refine transitive (rationalLE_congr swap (natCode_multiply c s)
    (multiply_monotone C _ _ (natCode_nonnegative c) h)) ?_
  exact rationalLE_congr (.eqRefl _) (natCode_multiply d t).eqSymm
    (natCode_order _ _ hc)

theorem relax_upper {d c s X : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le c d)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) X) (natCode s)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode c) X) (natCode s) := by
  exact rescale_upper hd (mul_le_mul_right s hc) h

#print axioms rescale_upper
#print axioms relax_upper

open RationalArithmetic (add)
open RationalAlgebra (multiply_add add_congr)
open RationalDivision (multiply_one_left rationalEq_recode add_rationalEq_congr)

theorem cancel_double {x y : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (add x x) (add y y)) : Γ ⊢[PRAAx] rationalLE x y := by
  have eq (u : PTm n) : Γ ⊢[PRAAx] multiply (natCode (one+one)) u ≐ add u u := by
    have e := (multiply_commutative (Γ := Γ) u (natCode one)).eqTrans (multiply_one_left u)
    refine (multiply_commutative _ _).eqTrans ?_
    refine (multiply_congr (.eqRefl u) (natCode_add one one).eqSymm).eqTrans ?_
    exact (multiply_add _ _ _).eqTrans ((add_congr e e).eqTrans
      (add_rationalEq_congr (rationalEq_recode _) (rationalEq_recode _)))
  exact cancel_scale (by ipra_le!) (rationalLE_congr (eq x).eqSymm (eq y).eqSymm h)

#print axioms cancel_double

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
