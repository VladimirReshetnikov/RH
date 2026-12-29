import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionTranslation

/-! # Left translation by a member fixes the sum

If multiplication by X carries the unit fibre to the fibre
of X and X itself lies in the unit fibre, the action of X fixes
every column of the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 825000
set_option maxRecDepth 20500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq matMul matEq_symm subst_matEq)
open RationalGreedySubspaceSelection (subst_matSum)
open RationalMatrixFamilies (subst_arguments)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A t : PTm 2} {q m d y X L v : PTm n}

theorem carriesIndex.fixes (hq : Γ ⊢[PRAAx] le two q)
    (bx : Γ ⊢[PRAAx] basisChange q m X L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (tr : Γ ⊢[PRAAx] carriesIndex t q m X L v)
    (hit : Γ ⊢[PRAAx] inst2 t X v ≐ inst2 t (unit q m) v) :
    let S := actionFiber t A q m d y v (unit q m)
    Γ ⊢[PRAAx] matEq (matMul (inst2 A X y) S d d d) S d d := by
  have e := carriesIndex.action hq bx act tr
  unfold actionFiber at e
  ipra_rw [hit] at e using [subst_matEq,subst_matSum,subst_arguments]
  exact matEq_symm e

#print axioms carriesIndex.fixes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
