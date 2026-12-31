import IPRADerivations.Analysis.LinearAlgebra.Gram.QuadraticRowVector
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Foundations.BackwardViability
import IPRADerivations.Foundations.BlockCoordinates

/-! # Recover quadratic coefficient rows from integral rational columns

Read each consecutive pair of numerators as one quadratic coefficient.
On columns with denominator one, reading the row back preserves every
rational value, including entries given by noncanonical codes. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.QBody

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.BackwardViability (bit_of_lt_two)
open RationalArgmin (rationalEq subst_rationalEq rationalEq_congr)
open RationalArithmetic (recode_equal)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalSignedInteger (normalize_one_congr)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coefficient (v j : PTm n) : QT n :=
  ⟨numeratorOf (Table.cell v (j*two) zero), numeratorOf (Table.cell v (j*two+one) zero)⟩

def fromColumns (V : PTm 2) : QBody :=
  bundle (k := 1) (coefficient (inst2 V (var 1) (var 2)) (var 0))

theorem from_columns_cell (V : PTm 2) (x i j : PTm n) :
    Γ ⊢[PRAAx] QT.eqFm ((fromColumns V).cell i j x)
      ⟨numeratorOf (Table.cell (inst2 V i x) (j*two) zero),
       numeratorOf (Table.cell (inst2 V i x) (j*two+one) zero)⟩ := by
  have e := bundle_at (Γ := Γ) (k := 1) (coefficient (inst2 V (var 1) (var 2)) (var 0)) j ![i,x]
  simp only [coefficient,subst_numeratorOf,Table.subst_cell,subst_inst2,
    PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,two,one] at e
  exact e

theorem from_columns_entry (V : PTm 2) (f x i r : PTm n) (hr : Γ ⊢[PRAAx] lt r (two*f)) :
    Γ ⊢[PRAAx] Table.cell (rowVector (fromColumns V) f x i) r zero ≐
      normalize (numeratorOf (Table.cell (inst2 V i x) r zero)) one := by
  have bound := Division.quo_lt_of_lt_mul Common.two_pos hr
  have row := row_vector_at (fromColumns V) f x i (quo r two) bound
  have pair := from_columns_cell (Γ := Γ) V x i (quo r two)
  have split := Foundations.BlockCoordinates.coordinate (Γ := Γ) r two Common.one_le_two
  ipra_rw [split] using [Table.subst_cell,subst_normalize,subst_numeratorOf]
  ipra_rcases bit_of_lt_two (div_mod_at (x := r) Common.two_pos).andE₂ as lo | hi with [row,pair]
  · ipra_rw [lo,add_zero] using [Table.subst_cell,subst_normalize,subst_numeratorOf]
    exact row.andE₁.eqTrans (normalize_one_congr pair.andE₁)
  · ipra_rw [hi] using [Table.subst_cell,subst_normalize,subst_numeratorOf]
    exact row.andE₂.eqTrans (normalize_one_congr pair.andE₂)

theorem from_columns_at (V : PTm 2) (f x i : PTm n)
    (h : Γ ⊢[PRAAx] integerRect (inst2 V i x) (two*f) one) :
    Γ ⊢[PRAAx] matEq (rowVector (fromColumns V) f x i) (inst2 V i x) (two*f) one := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [h] using [subst_integerRect,subst_inst2,subst_rowVector,
    subst_rationalEq,Table.subst_cell]
  ipra_scope [r,c] sh Δ shifting [f,x,i]
  ipra_rw [Order.eq_zero_of_lt_one hc] using [subst_rationalEq,Table.subst_cell]
  have e := recode_equal (Γ := Δ) (Table.cell (inst2 V i' x') r zero)
  unfold RationalArithmetic.recode at e
  ipra_rw [integer_at h hr (le_refl one)] at e using [subst_rationalEq,subst_normalize]
  exact rationalEq_congr (from_columns_entry V f' x' i' r hr).eqSymm (.eqRefl _) e

#print axioms from_columns_cell
#print axioms from_columns_entry
#print axioms from_columns_at

end LeanProofs.IPRA.QBody
