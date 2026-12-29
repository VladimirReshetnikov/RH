import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSumEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalShiftedColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotOrderLookup
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # Comparing shifted trace sums with a common contribution

At the group element recovered from tensor index j, split the shifted
sum into a shared value and a sum of residual terms indexed by j.
The latter already give the row in tensor order. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total subst_total args subst_args permutation)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_refl rationalEq_recode
  subtract_rationalEq_congr subtract_after_add)
open RationalFiniteSum (sum subst_sum)
open RationalGreedySubspaceSelection (matSumCellBody matSum rowSumEntries matEq_of_rowSumEntries)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub_at)
open RationalPermutationMatrix (shiftedDiagonal)
open RationalPermutationSum (copies)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {q p d f a X C k x j : PTm n}

def shiftedValue (q p d f a X g : PTm n) :=
  let N := total q p d f
  sum (shiftedDiagonal (copies (permutation true))) (a*N)
    (pairT X (pairT N (pairT g (args q p d f))))

def shiftedExpansionAt (F : PTm 2) (q p d f a X C k x j : PTm n) :=
  let g := leftSlotIndex q p d f j
  rationalEq (shiftedValue q p d f a X g)
    (add (sum (matSumCellBody F) k (pairT x (pairT zero j))) (cell C g zero))

def shiftedExpansion (F : PTm 2) (q p d f a X C k x : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    shiftedExpansionAt F (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift a) (Syn.shift X) (Syn.shift C) (Syn.shift k) (Syn.shift x) (var 0))

ipra_subst shiftedValue [subst_sum,subst_total,subst_args]
ipra_subst shiftedExpansionAt [subst_rationalEq,subst_shiftedValue,subst_leftSlotIndex,
  RationalArithmetic.subst_add,subst_sum,subst_cell]
ipra_subst shiftedExpansion [Syn.shift_subst,Syn.subst_shift,subst_total,subst_shiftedExpansionAt]

theorem shiftedExpansion_at (e : Γ ⊢[PRAAx] shiftedExpansion F q p d f a X C k x)
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    Γ ⊢[PRAAx] shiftedExpansionAt F q p d f a X C k x j := by
  ipra_elim e at j with [hj] using [shiftedExpansion,subst_shiftedExpansionAt,subst_total]

theorem shiftedExpansion_entry (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) (e : Γ ⊢[PRAAx] shiftedExpansionAt F q p d f a X C k x j) :
    let D := leftSlotRows q p d f (shiftedColumn q p d f a X) C one
    Γ ⊢[PRAAx] rationalEq (cell D zero j) (sum (matSumCellBody F) k (pairT x (pairT zero j))) := by
  have hg := leftSlotIndex_lt hq hp hj
  have eq := rationalEq_trans (rationalEq_of_eq (shiftedColumn_at a X hg)) e
  refine rationalEq_trans (leftSlotRows_at hq hp (le_refl one) hj) ?_
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode _)
  exact ipra_chain [matSub_at _ _ _ _ _ _ hg (le_refl one),
    subtract_rationalEq_congr eq (rationalEq_refl _),subtract_after_add _ _]

theorem shiftedExpansion_rows (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (e : Γ ⊢[PRAAx] shiftedExpansion F q p d f a X C k x) :
    let N := total q p d f
    let D := leftSlotRows q p d f (shiftedColumn q p d f a X) C one
    Γ ⊢[PRAAx] matEq D (matSum F k x N) one N := by
  apply matEq_of_rowSumEntries
  unfold rowSumEntries
  ipra_enter [hj] with [hq,hp,e] using [subst_shiftedExpansion,subst_total,subst_leftSlotRows,
    subst_shiftedColumn,subst_rationalEq,subst_cell,subst_sum]
  exact shiftedExpansion_entry hq hp hj (shiftedExpansion_at e hj)

#print axioms shiftedExpansion_at
#print axioms shiftedExpansion_entry
#print axioms shiftedExpansion_rows

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
