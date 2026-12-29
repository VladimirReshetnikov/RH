import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularCoisometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularMatrixGroup
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantAction

/-! # Separating the regular action at a marked coordinate

The action at a general index is the product of the single
coordinate action and the action of the other coordinates.
At zero the marked coordinate represents the group identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 23500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalRowIndependence (transpose)
open RationalMatrixAlgebra
open RationalInvariantSubspace (action_mul)
open RationalProjectedEnergy.Regular (action_mul_transpose regular_action)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t i : PTm n}

theorem fixedAction_orthogonal (l : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    let k := l*Simultaneous.total q p d f
    let L := fixedAction q p d f j r t l i
    Γ ⊢[PRAAx] matEq (matMul L (transpose L k k) k k k) (identityMat k) k k :=
  action_mul_transpose l (Simultaneous.total_pos d f hq hp)
    (Simultaneous.permutes_ranks hq hp (fixedIndex_lt hq hp hj hr ht hi))

theorem fixedAction_product (l : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] matEq (fixedAction q p d f j r t l i)
      (matMul (fixedAction q p d f j zero zero l i) (fixedAction q p d f j r t l zero) k k k) k k := by
  have hm := Tuple.total_pos d one hq
  have ht' := Common.one_le_mul _ _ (pw_one_le hm (monus f (succ j))) (Tuple.total_pos d f hp)
  have axis := fixedIndex_lt hq hp hj (pw_one_le hm j) ht' hi
  have base := fixedIndex_lt hq hp hj hr ht hm
  have u := action_mul (regular_action l d f hq hp) axis base
  ipra_rw [fixedIndex_product hq hp hj hr ht hi] at u using [subst_matEq,subst_inst2]
  exact u

#print axioms fixedAction_orthogonal
#print axioms fixedAction_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
