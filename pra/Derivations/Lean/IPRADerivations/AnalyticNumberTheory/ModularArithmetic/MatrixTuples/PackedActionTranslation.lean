import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRightTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKeptProducts

/-! # Translating a sum of actions on one fibre

The two permutations of the whole packed ring compute the same
sum at X. Their values show that the sum at the unit commutes
with the action of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1630000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalFiberSum (transportsTest)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra
open RationalMatrixFamilies

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2} {q m X L d y v : PTm n}

def actionFiber (t A : PTm 2) (q m d y v X : PTm n) :=
  matSum (kept t A) (size q m m) (arguments (inst2 t X v) d v y) d

ipra_subst actionFiber [subst_matSum,subst_size,subst_arguments,subst_inst2]

theorem carriesIndex.action (hq : Γ ⊢[PRAAx] le two q)
    (bx : Γ ⊢[PRAAx] basisChange q m X L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (tr : Γ ⊢[PRAAx] carriesIndex t q m X L v) :
    Γ ⊢[PRAAx] matEq (actionFiber t A q m d y v X)
      (matMul (inst2 A X y) (actionFiber t A q m d y v (unit q m)) d d d) d d := by
  refine sum_left (left_permutation m hq (basisChange_reverse hq bx) bx.andE₂.andE₂) ?_
  unfold corresponds
  have hx := bx.andE₁
  ipra_enter [hi] with [hx,act,tr] using [subst_carriesIndex,subst_carriesRight,
    subst_multiplicativeAction,subst_size,subst_matEq,
    subst_inst2,subst_arguments,subst_matMul,subst_unit,subst_leftData]
  ipra_scope i _ _
  ipra_specialize tr at i as test with [hi] using [carriesIndex,transportsTest,subst_eqb,
    subst_size,subst_inst2,subst_leftData,subst_unit]
  refine kept_mul_left test ?_
  ipra_rw [leftPerm_at] using [subst_matEq,subst_inst2]
  exact multiplicativeAction.atIndex act hx hi

theorem carriesRight.action (hq : Γ ⊢[PRAAx] le two q)
    (bx : Γ ⊢[PRAAx] basisChange q m X L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (tr : Γ ⊢[PRAAx] carriesRight t q m X L v) :
    Γ ⊢[PRAAx] matEq (actionFiber t A q m d y v X)
      (matMul (actionFiber t A q m d y v (unit q m)) (inst2 A X y) d d d) d d := by
  refine sum_corresponds_right (right_permutation m hq (basisChange_reverse hq bx) bx.andE₂.andE₂) ?_
  unfold correspondsRight
  have hx := bx.andE₁
  ipra_enter [hi] with [hx,act,tr] using [subst_carriesIndex,subst_carriesRight,
    subst_multiplicativeAction,subst_size,subst_matEq,
    subst_inst2,subst_arguments,subst_matMul,subst_unit,subst_rightData]
  ipra_scope i _ _
  ipra_specialize tr at i as test with [hi] using [carriesRight,transportsTest,subst_eqb,
    subst_size,subst_inst2,subst_rightData,subst_unit]
  refine kept_mul_right test ?_
  ipra_rw [rightPerm_at] using [subst_matEq,subst_inst2]
  exact multiplicativeAction.atIndex act hi hx

theorem actionFiber.commutes (hq : Γ ⊢[PRAAx] le two q)
    (bx : Γ ⊢[PRAAx] basisChange q m X L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (l : Γ ⊢[PRAAx] carriesIndex t q m X L v)
    (r : Γ ⊢[PRAAx] carriesRight t q m X L v) :
    let S := actionFiber t A q m d y v (unit q m)
    Γ ⊢[PRAAx] matEq (matMul (inst2 A X y) S d d d) (matMul S (inst2 A X y) d d d) d d :=
  matEq_trans (matEq_symm (carriesIndex.action hq bx act l)) (carriesRight.action hq bx act r)

#print axioms carriesIndex.action
#print axioms carriesRight.action
#print axioms actionFiber.commutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
