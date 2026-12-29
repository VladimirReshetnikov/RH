import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularKernel

/-! # Reading columns after the transposed action of a single slot

The copy number and the complementary coordinates stay fixed.
The marked coordinate changes by inverse left translation. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (cell_congr matMul subst_matMul matEq_at matMul_congr_right)
open RationalPermutationMatrix (mul_right_at transpose_inverse)
open RationalPermutationSum (copies copies_block copies_permutes)
open RationalProjectedEnergy.Regular (eval_action inverse_copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f j r t b w l i m x : PTm n}

def slotColumn (q p d f j r t b w : PTm n) :=
  b*Simultaneous.total q p d f + fixedIndex q p d f j r t w

ipra_subst slotColumn [Simultaneous.subst_total,subst_fixedIndex]

theorem slotColumn_lt (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) (hb : Γ ⊢[PRAAx] lt b l) :
    Γ ⊢[PRAAx] lt (slotColumn q p d f j r t b w) (l*Simultaneous.total q p d f) :=
  Order.mul_add_lt_mul hb (fixedIndex_lt hq hp hj hr ht hw)

theorem slotColumn_move (b : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one)) :
    let z := pairT (fixedIndex q p d f j zero zero i) (Simultaneous.args q p d f)
    Γ ⊢[PRAAx] inst2 (copies (Simultaneous.permutation true)) (slotColumn q p d f j r t b w)
      (pairT (Simultaneous.total q p d f) z) ≐
      slotColumn q p d f j r t b (tupleMul q d (tupleInv q d i) w) := by
  intro z
  exact (copies_block (Simultaneous.permutation true) b z (Simultaneous.total_pos d f hq hp)
    (fixedIndex_lt hq hp hj hr ht hw)).eqTrans (congrAdd (.eqRefl _) (fixedIndex_move hq hp hj hr ht hi hw))

theorem slotTranspose_at (H : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) (hw : Γ ⊢[PRAAx] lt w (Tuple.total q d one))
    (hb : Γ ⊢[PRAAx] lt b l) (hx : Γ ⊢[PRAAx] lt x m) :
    let k := l*Simultaneous.total q p d f
    Γ ⊢[PRAAx] rationalEq (cell (matMul H (transpose (fixedAction q p d f j zero zero l i) k k)
        m k k) x (slotColumn q p d f j r t b w))
      (cell H x (slotColumn q p d f j r t b (tupleMul q d (tupleInv q d i) w))) := by
  intro k
  have hm := Tuple.total_pos d one hq
  have axis := fixedIndex_lt hq hp hj (pw_one_le hm j)
    (Common.one_le_mul _ _ (pw_one_le hm (monus f (succ j))) (Tuple.total_pos d f hp)) hi
  have hv := slotColumn_lt hq hp hj hr ht hw hb
  have perm := copies_permutes l (Simultaneous.total_pos d f hq hp) (Simultaneous.permutes_ranks hq hp axis)
  have tr := transpose_inverse (inverse_copies l hq hp axis)
  unfold fixedAction RationalProjectedEnergy.Regular.Span.columnActions
  ipra_rw [eval_action] using [subst_rationalEq,subst_cell,subst_matMul,subst_transpose]
  refine rationalEq_trans (matEq_at (matMul_congr_right H m k k tr) hx hv) ?_
  refine rationalEq_trans (mul_right_at H perm hx hv) (rationalEq_of_eq ?_)
  exact cell_congr (.eqRefl H) (.eqRefl x) (slotColumn_move b hq hp hj hr ht hi hw)

#print axioms slotColumn_lt
#print axioms slotColumn_move
#print axioms slotTranspose_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
