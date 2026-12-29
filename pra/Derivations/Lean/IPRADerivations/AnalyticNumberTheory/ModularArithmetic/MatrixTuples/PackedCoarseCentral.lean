import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseRight
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # The identity sum commutes with every deep basis change

Left and right translation give the same fibre. The resulting
commutation relation holds for every normalization of the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (subst_commutes commute_scale)
open RationalGreedySubspaceSelection (subst_matSum)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixFamilies (subst_arguments)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p d a h m y X L : PTm n}

theorem identityOperator.commutes (c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a d h)) d m y)
    (bx : Γ ⊢[PRAAx] basisChange (pw p (signatureDepth a d h)) d X L) :
    let J := identityOperator A p d a h c m y
    Γ ⊢[PRAAx] matEq (matMul (inst2 A X y) J m m m) (matMul J (inst2 A X y) m m m) m m := by
  let Q := pw p (signatureDepth a d h)
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a d h))
  have e : Γ ⊢[PRAAx] RationalCyclicAction.commutes (inst2 A X y)
      (actionFiber (coarseTag deepLifts) A Q d m y (coarseData p a d h) (unit Q d)) m :=
    actionFiber.commutes hq bx act (coarseTag.carries hp bx) (coarseTag.carries_right hp bx)
  dsimp only [actionFiber,Q] at e
  ipra_rw [coarseTag.identity a d h hp] at e using [subst_commutes,subst_matSum,subst_arguments]
  exact commute_scale c e

#print axioms identityOperator.commutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
