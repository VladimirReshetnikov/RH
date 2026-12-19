import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds

/-! # Relaxing the scale of a lower bound with an additive error -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative
  natCode_order add_monotone)
open RationalArgmin (rationalEq rationalLE rationalLE_congr reflexive transitive eq_le)
open RationalArithmetic (add multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative multiply_add add_congr
  add_commutative add_associative)
open RationalDivision (subtract rationalEq_of_eq multiply_rationalEq_congr rationalEq_refl)
open RationalRepresentationOrder (positive_natCode_of_pos)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_scale {d x y : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) x) (multiply (natCode d) y)) :
    Γ ⊢[PRAAx] rationalLE x y :=
  RationalPositiveDefiniteInverse.cancel_positive_rationalLE (positive_natCode_of_pos hd) h

theorem relax_lower {d c a s X : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (hc : Γ ⊢[PRAAx] le c d)
    (h : Γ ⊢[PRAAx] rationalLE (natCode (d*a)) (add (natCode s) (multiply (natCode d) X))) :
    Γ ⊢[PRAAx] rationalLE (natCode (c*a)) (add (natCode s) (multiply (natCode c) X)) := by
  let C := natCode c
  let D := natCode d
  have swap (x : PTm n) : Γ ⊢[PRAAx] multiply C (multiply D x) ≐ multiply D (multiply C x) :=
    (multiply_associative _ _ _).eqSymm.eqTrans
      ((multiply_congr (multiply_commutative C D) (.eqRefl x)).eqTrans (multiply_associative _ _ _))
  have lo := multiply_monotone C _ _ (natCode_nonnegative c)
    (rationalLE_congr (natCode_multiply d a).eqSymm (.eqRefl _) h)
  have eq := (swap (natCode a)).eqTrans (multiply_congr (.eqRefl _) (natCode_multiply c a))
  have wide := rationalLE_congr (natCode_multiply c s).eqSymm (natCode_multiply d s).eqSymm
    (natCode_order _ _ (mul_le_mul_right s hc))
  apply cancel_scale hd
  exact transitive (rationalLE_congr eq (multiply_add _ _ _) lo)
    (rationalLE_congr (.eqRefl _) (multiply_add _ _ _).eqSymm
      (add_monotone _ _ _ _ wide (eq_le (rationalEq_of_eq (swap X)))))

theorem split_lower {c a s u X Y Z : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (natCode (c*a)) (add (natCode s) (multiply (natCode c) X)))
    (eq : Γ ⊢[PRAAx] rationalEq X (add Y Z))
    (cost : Γ ⊢[PRAAx] rationalLE (multiply (natCode c) Z) (natCode u)) :
    Γ ⊢[PRAAx] rationalLE (subtract (natCode (c*a)) (natCode (s+u))) (multiply (natCode c) Y) := by
  let C := natCode c
  have e := (multiply_rationalEq_congr (rationalEq_refl (Γ := Γ) C) eq).eqTrans
    ((multiply_add C Y Z).eqTrans (add_commutative _ _))
  have first := rationalLE_congr (.eqRefl _)
    ((add_congr (.eqRefl (natCode s)) e).eqTrans (add_associative _ _ _).eqSymm) h
  have second := rationalLE_congr (.eqRefl _) (natCode_add s u)
    (add_monotone _ _ _ _ (reflexive _) cost)
  exact subtract_le (transitive first (add_monotone _ _ _ _ second (reflexive _)))

#print axioms relax_lower
#print axioms split_lower

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
