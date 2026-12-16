import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEnergyComparison

/-! # Lower bounds from complementary rational estimates -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalEnergyComparison

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_add natCode_multiply natCode_nonnegative
  natCode_order add_monotone)
open RationalArgmin (rationalEq rationalLE rationalLE_congr reflexive transitive eq_le)
open RationalArithmetic (add negative multiply multiply_monotone)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative multiply_add add_congr
  add_commutative add_associative)
open RationalDivision (subtract subtract_self add_subtract_cancel_left rationalEq_trans
  rationalEq_of_eq rationalEq_recode rationalEq_symm add_zero_left)
open RationalOrthogonalBasis (rationalLE_of_rationalEq rationalLE_of_rationalEq_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_add {x y z : PTm n} (h : Γ ⊢[PRAAx] rationalLE (add z x) (add z y)) :
    Γ ⊢[PRAAx] rationalLE x y := by
  have eq (u : PTm n) : Γ ⊢[PRAAx] rationalEq (add (negative z) (add z u)) u := by
    refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode u)
    refine (add_associative _ _ _).eqSymm.eqTrans ?_
    exact (add_congr ((add_commutative _ _).eqTrans (subtract_self z)) (.eqRefl u)).eqTrans
      (add_zero_left u)
  exact rationalLE_of_rationalEq (eq x) (eq y) (add_monotone _ _ _ _ (reflexive _) h)

theorem subtract_le {x y z : PTm n} (h : Γ ⊢[PRAAx] rationalLE x (add z y)) :
    Γ ⊢[PRAAx] rationalLE (subtract x z) y := by
  have eq := rationalEq_trans (rationalEq_of_eq (add_subtract_cancel_left (Γ := Γ) z x))
    (rationalEq_recode x)
  exact cancel_add (transitive (eq_le eq) h)

theorem complement_bound {a d s X Y : PTm n}
    (pair : Γ ⊢[PRAAx] add Y X ≐ add (natCode a) (natCode a))
    (upper : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) Y) (natCode (d*a+s))) :
    Γ ⊢[PRAAx] rationalLE (natCode (d*a)) (add (natCode s) (multiply (natCode d) X)) := by
  let D := natCode d
  have eq := (multiply_add (Γ := Γ) D Y X).eqSymm.eqTrans
    ((multiply_congr (.eqRefl D) pair).eqTrans ((multiply_add D _ _).eqTrans
      (add_congr (natCode_multiply d a) (natCode_multiply d a))))
  have h := add_monotone _ _ _ _ upper (reflexive (multiply D X))
  have right := (add_congr (natCode_add (Γ := Γ) (d*a) s).eqSymm (.eqRefl (multiply D X))).eqTrans
    (add_associative _ _ _)
  exact cancel_add (rationalLE_congr eq right h)

#print axioms complement_bound

end LeanProofs.IPRA.Analysis.RationalEnergyComparison
