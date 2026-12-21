import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! Signed rational order at zero for native represented values and products. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.Analysis.RationalOppositeSignProduct

open_ipra
open RationalAlgebra (multiply_monotone_right positive_product)
open RationalArgmin (denominator_positive rationalLE rationalLE_congr)
open RationalArithmetic (multiply multiply_guard order_of_representations represents)
open RationalFiniteSum (canonical_equal)
open RationalNormalForm (normalize_well_formed)
open RationalRepresentations (represents_multiply represents_self)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonpositive_of_representation (r : PTm n) (a : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] represents r a D) (ha : Γ ⊢[PRAAx] le a.pos a.neg) :
    Γ ⊢[PRAAx] rationalLE r (natCode zero) := by
  apply order_of_representations _ _ _ _ _ _ hr (natCode_represents zero) hD (le_refl one)
  refine zle_of_toZ (u := a*ZT.ofNat one) (v := ZT.ofNat zero*ZT.ofNat D) (monus a.neg a.pos) ?_
  have e := natEq (eq_add_of_le ha)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  linear_combination -e

theorem nonnegative_of_representation (r : PTm n) (a : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hr : Γ ⊢[PRAAx] represents r a D) (ha : Γ ⊢[PRAAx] le a.neg a.pos) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) r := by
  apply order_of_representations _ _ _ _ _ _ (natCode_represents zero) hr (le_refl one) hD
  refine zle_of_toZ (u := ZT.ofNat zero*ZT.ofNat D) (v := a*ZT.ofNat one) (monus a.pos a.neg) ?_
  have e := natEq (eq_add_of_le ha)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  linear_combination -e

/-- Multiplication normalizes the product, so this is equality of codes
even if the input `b` is not in normal form. -/
theorem multiply_natCode_zero (b : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode zero) b ≐ natCode zero := by
  have z := natCode_represents (Γ := Γ) zero
  have prod := represents_multiply _ _ _ _ _ _ z (represents_self b)
  refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one))
    prod z (positive_product (le_refl one) (denominator_positive b)) (le_refl one) ?_
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_zero, map_zero, Q.mk_one, map_one]
  ring

theorem multiply_nonneg (a b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a) (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b) :
    Γ ⊢[PRAAx] rationalLE (natCode zero) (multiply a b) :=
  rationalLE_congr (multiply_natCode_zero b) (.eqRefl _)
    (multiply_monotone_right _ _ b (nonnegative_of_lower _ _ (natCode_nonnegative zero) hb) ha)

theorem multiply_nonpos_of_nonpos_of_nonneg (a b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE a (natCode zero)) (hb : Γ ⊢[PRAAx] rationalLE (natCode zero) b) :
    Γ ⊢[PRAAx] rationalLE (multiply a b) (natCode zero) :=
  rationalLE_congr (.eqRefl _) (multiply_natCode_zero b)
    (multiply_monotone_right _ _ b (nonnegative_of_lower _ _ (natCode_nonnegative zero) hb) ha)

theorem multiply_nonpos_of_nonneg_of_nonpos (a b : PTm n)
    (ha : Γ ⊢[PRAAx] rationalLE (natCode zero) a) (hb : Γ ⊢[PRAAx] rationalLE b (natCode zero)) :
    Γ ⊢[PRAAx] rationalLE (multiply a b) (natCode zero) :=
  rationalLE_congr (RationalAlgebra.multiply_commutative b a) (.eqRefl _)
    (multiply_nonpos_of_nonpos_of_nonneg b a hb ha)

end LeanProofs.IPRA.Analysis.RationalOppositeSignProduct
