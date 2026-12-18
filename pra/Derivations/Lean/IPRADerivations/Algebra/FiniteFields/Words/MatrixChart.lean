import IPRADerivations.Algebra.FiniteFields.Words.MatrixAction
import IPRADerivations.Algebra.FiniteFields.Words.Translation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMapSteps

/-! # The cyclic chart and scalar system of a finite field

All inputs come from a valid irreducible polynomial word. The
nonzero inverse is read from the existing finite-field group.
The first row then counts the full commutant without a separate
classification of its elements. -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open WordField
open WordField.Annihilator (point point_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
open PackedRectangle (rowChart representsRow commutes rightUnits unit commutesWith scalarSystem
  homCount subst_representsRow scalarRows_of_chart chart_count)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a b : PTm n}

def fieldData (p d H : PTm n) := pairT (pairT p d) H

def scalarMatrix : PTm 2 :=
  multiplicationMatrix (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (var 1)) (var 0)

def inverseMatrix : PTm 2 :=
  let p := fstT (fstT (var 1))
  let d := sndT (fstT (var 1))
  let H := sndT (var 1)
  multiplicationMatrix p d H (back p d H (var 0))

ipra_subst fieldData

theorem scalarMatrix_at (p d H a : PTm n) :
    Γ ⊢[PRAAx] inst2 scalarMatrix a (fieldData p d H) ≐ multiplicationMatrix p d H a := by
  unfold fieldData
  ipra_eval [scalarMatrix,subst_multiplicationMatrix]

theorem inverseMatrix_at (p d H a : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseMatrix a (fieldData p d H) ≐ multiplicationMatrix p d H (back p d H a) := by
  unfold fieldData
  ipra_eval [inverseMatrix,subst_multiplicationMatrix,subst_back]

theorem matrix_commutes (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d)) :
    Γ ⊢[PRAAx] commutes p d (multiplicationMatrix p d H b) (multiplicationMatrix p d H a) := by
  refine (matrix_product h ha hb).eqTrans (Prf.eqTrans ?_ (matrix_product h hb ha).eqSymm)
  ipra_rw [comm h a b] using [subst_multiplicationMatrix]

theorem field_chart (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] rowChart scalarMatrix p d (companionMatrix p d H) (fieldData p d H) := by
  refine .andI (companion_matrix h) ?_
  ipra_enter [ha] with [h] using [subst_valid,subst_representsRow,subst_inst2,subst_fieldData,subst_companionMatrix]
  ipra_rw [scalarMatrix_at] using [subst_representsRow]
  exact .andI (matrix_lt _ h) (.andI (matrix_commutes h ha (point_lt h)) (matrix_first h ha))

theorem matrix_right_inverse (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] PackedRectangle.mul p d d d (multiplicationMatrix p d H a)
      (multiplicationMatrix p d H (back p d H a)) ≐ unit p d := by
  refine (matrix_product h ha.andE₁ (back_mem h ha).andE₁).eqTrans ?_
  ipra_rw [(comm h a _).eqTrans (back_mul h ha)] using [subst_multiplicationMatrix]
  exact matrix_one h

theorem field_units (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] rightUnits scalarMatrix inverseMatrix p d (fieldData p d H) := by
  unfold rightUnits
  ipra_enter [ha,hb] with [h] using [subst_valid,subst_fieldData,subst_inst2,
    PackedRectangle.subst_mul,PackedRectangle.subst_unit]
  ipra_rw [scalarMatrix_at,inverseMatrix_at] using [PackedRectangle.subst_mul]
  exact matrix_right_inverse h (.andI hb (OrderTactics.ne_zero_of_one_le ha))

theorem field_system (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] scalarSystem scalarMatrix inverseMatrix p d (companionMatrix p d H) (fieldData p d H) := by
  refine .andI (scalarRows_of_chart (pos h) h.andE₂.andE₁ (field_chart h)) (.andI (field_units h) ?_)
  unfold commutesWith
  ipra_enter [_ha,hb] with [h] using
    [subst_valid,subst_fieldData,subst_inst2,PackedRectangle.subst_mul,subst_companionMatrix]
  ipra_rw [scalarMatrix_at] using [PackedRectangle.subst_mul]
  exact matrix_commutes h hb (point_lt h)

theorem companion_count (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] homCount p d d (companionMatrix p d H) (companionMatrix p d H) ≐ pw p d :=
  chart_count (pos h) (field_chart h)

#print axioms field_chart
#print axioms field_system
#print axioms companion_count

end LeanProofs.IPRA.Algebra.FiniteFields
