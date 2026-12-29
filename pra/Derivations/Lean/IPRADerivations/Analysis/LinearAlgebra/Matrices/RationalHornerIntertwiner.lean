import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerCompanion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalHornerTransport

/-! # An intertwiner from the Horner companion

The successive Horner values applied to any fixed vector form
a map from the companion action to the original matrix. Only the
last column uses annihilation. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 22500

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra


open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_comm)
open RationalCharacteristicVariation (monicAnnihilator subst_monicAnnihilator)
open RationalColumnList (axis subst_axis sameOnAxes)
open RationalCyclicAction (standard_column)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_eq_mul_left scaleMat_mul_left)
open RationalMatrixTraceAndProjectors (matSub_eq_of_add matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {A m d y j : PTm n}

theorem scalarHorner_vector_step (F : PTm 2) (A m y v : PTm n) (hj : Γ ⊢[PRAAx] lt j d) :
    let H := fun i => matMul (scalarHorner F A m d y i) v m m one
    Γ ⊢[PRAAx] matEq (H (succ (succ j))) (matAdd (matMul A (H (succ j)) m m one)
      (scaleMat (inst2 F (succ j) y) v m one) m one) m one := by
  intro H
  dsimp only [H]
  let P := scalarHorner F A m d y (succ j)
  have e := scalarHorner_intertwines (A := A) (S := A) (B := A) (m := m) (r := m) (d := d) F y (Order.succ_le_succ (le_of_lt hj))
    (matEq_refl (Γ := Γ) (matMul A A m m m) m m)
  ipra_rw [scalarHorner_succ F A m y (k := succ j) (d := d) hj] using [subst_matEq,subst_matMul]
  refine matEq_trans (matMul_add_left _ _ _ _ _ _) (matEq_trans (matAdd_comm _ _ _ _)
    (matAdd_congr_matEq ?_ (matEq_symm (scaleMat_eq_mul_left _ _ _ _))))
  exact matEq_trans (matMul_congr_left v m m one e) (matMul_assoc A P v m m m one)

theorem prefixMap_shift (v : PTm n) (hj : Γ ⊢[PRAAx] lt j d)
    (h : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    let X := prefixMap F A m d y v
    let C := hornerCompanion F d y
    Γ ⊢[PRAAx] matEq (matMul (matMul A X m m d) (axis d j) m d one)
      (matMul (matMul X C m d d) (axis d j) m d one) m one := by
  intro X C
  have col := matEq_trans (standard_column C d d j hj) (hornerCompanion_column F y hj)
  have head := prefixMap_first v (le_trans (Common.one_le_succ j) hj) h
  have a := matEq_trans (matMul_assoc A X (axis d j) m m d one)
    (matMul_congr_right A m m one (prefixMap_column F A m y v hj))
  refine matEq_trans a (matEq_symm (matEq_trans (matMul_assoc X C (axis d j) m d d one)
    (matEq_trans (matMul_congr_right X m d one col) (matEq_trans (matMul_sub_right _ _ _ _ _ _) ?_))))
  exact matSub_eq_of_add (matEq_trans (prefixMap_next v hj h) (scalarHorner_vector_step F A m y v hj))
    (matEq_trans (scaleMat_mul_left _ _ _ _ _ _) (scaleMat_congr_matEq (rationalEq_refl _) head))

theorem prefixMap_intertwines (v : PTm n)
    (h : Γ ⊢[PRAAx] monicAnnihilator F A m d y) :
    let X := prefixMap F A m d y v
    Γ ⊢[PRAAx] matEq (matMul A X m m d) (matMul X (hornerCompanion F d y) m d d) m d := by
  dsimp only
  apply sameOnAxes.equal
  unfold sameOnAxes
  ipra_enter [hj] with [h] using [subst_monicAnnihilator,subst_matEq,subst_matMul,
    subst_prefixMap,subst_hornerCompanion,subst_axis]
  exact prefixMap_shift _ hj h

#print axioms scalarHorner_vector_step
#print axioms prefixMap_shift
#print axioms prefixMap_intertwines

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
