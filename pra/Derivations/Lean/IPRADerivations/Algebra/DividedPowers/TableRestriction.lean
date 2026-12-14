import IPRADerivations.Algebra.DividedPowers.TableDifferential

/-! # Restriction of the divided-power ring to a shorter table

The class at the shorter length is independent of the choice of
representative at full length. A derivative computed at full length
restricts to the derivative of the same input at the shorter length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)

abbrev atLength (c : TableContext Γ) (i : PTm n) : TableContext Γ := {c with N := i}

include hi in
theorem of_table_reduced_long (X : PTm n) :
    ofTable (atLength c i) (reduceTable c X) = ofTable (atLength c i) X :=
  (of_table_sequence_long (atLength c i) _ c.N _ hi).trans (of_table_reduced (atLength c i) X)

variable [ModularCoefficients]

def restrict : Carrier c →+* Carrier (atLength c i) where
  toFun := Quotient.lift (ofTable (atLength c i)) fun X Y h =>
    (of_table_reduced_long c i hi X).symm.trans
      ((of_table_congr (atLength c i) h).trans (of_table_reduced_long c i hi Y))
  map_zero' := (of_table_sequence_long (atLength c i) _ c.N _ hi).trans (of_table_zero _)
  map_one' := of_table_unit_long (atLength c i) c.N hi
  map_mul' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_mul_long (atLength c i) c.N _ _ hi
  map_add' a b := by
    induction a using table_ind c
    induction b using table_ind c
    exact of_table_add_long (atLength c i) c.N _ _ hi

theorem restrict_table (X : PTm n) :
    restrict c i hi (ofTable c X) = ofTable (atLength c i) X := rfl

theorem restrict_slope (X : PTm n) :
    restrict c i hi (slope c X) = slope (atLength c i) X :=
  of_table_sequence_long (atLength c i) (derivative jetEntry) c.N X hi

#print axioms of_table_reduced_long
#print axioms restrict
#print axioms restrict_table
#print axioms restrict_slope

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
