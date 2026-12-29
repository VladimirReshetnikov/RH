import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTupleAction
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleDifference

/-! # Entries of a sampled regular action on a table of translates

The entry in row i and column j is the sum of f(i⁻¹ g j) over the
sampled tuples g. Repeated samples are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalTranslatedRank

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Tuple
  (total subst_total args subst_args permutation permutation_at move subst_move move_lt
   move_congr move_assoc move_units relative_left undo_move total_pos permutes_ranks)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum sum_ext term termwiseEq)
open RationalGreedySubspaceSelection (matSum matSum_at)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalMatrixAlgebra (matMul matEq_at subst_matMul)
open RationalMetricTraceInequalities (sum_right right_at)
open RationalProjectedEnergy (inInterval interval_at subst_inInterval cosetIndex cosetData
  subst_cosetData coset_index_at)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d k g i j L z l : PTm n} {t : PTm 2}

/-- The relative index of g⁻¹ i and j is i⁻¹ (g j). -/
theorem tuple_relative_coset (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total p d k)) (hi : Γ ⊢[PRAAx] lt i (total p d k))
    (hj : Γ ⊢[PRAAx] lt j (total p d k)) :
    let u := args p d k
    let tr := fun rev a b => inst2 (permutation rev) b (pairT a u)
    Γ ⊢[PRAAx] tr true (tr true g i) j ≐ tr false (move true p d k i zero) (tr false g j) := by
  dsimp only
  ipra_rw* [permutation_at] using [subst_move,subst_inst2,subst_pairT]
  have hz : Γ ⊢[PRAAx] lt zero (total p d k) := total_pos d k hp
  have inv := move_lt true hp hi hz
  have gj := move_lt false hp hg hj
  refine (relative_left hp hg (move_lt true hp hg hi) hj).eqSymm.eqTrans ?_
  refine (move_congr true _ _ _ (undo_move true hp hg hi) (.eqRefl _)).eqTrans ?_
  have e := (move_assoc hp hi inv gj).eqSymm.eqTrans
    ((move_congr false _ _ _ (undo_move true hp hi hz) (.eqRefl _)).eqTrans (move_units hp gj).andE₁)
  exact (move_congr true _ _ _ (.eqRefl i) e.eqSymm).eqTrans
    (undo_move false hp hi (move_lt false hp inv gj))

theorem tuple_action_coset_at (f : PTm 2) (y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt (inst2 t l z) (total p d k))
    (hi : Γ ⊢[PRAAx] lt i (total p d k)) (hj : Γ ⊢[PRAAx] lt j (total p d k)) :
    let m := total p d k
    let u := args p d k
    let x := pairT z (pairT m u)
    let idx := cosetIndex t (permutation false)
    let a := cosetData (move true p d k i zero) j z u
    Γ ⊢[PRAAx] rationalEq (cell (matMul (inst2 (moved t tupleAction) l x)
      (tupleTable f p d k y) m m m) i j) (inst2 (moved idx f) l (pairT a y)) := by
  dsimp only
  ipra_rw [moved_at t tupleAction,tuple_action_at,moved_at _ f,coset_index_at]
    using [subst_rationalEq,subst_cell,subst_matMul,subst_inst2]
  have range := (permutes_ranks hp hg).andE₂.andE₁
  refine rationalEq_trans (RationalPermutationMatrix.mul_at _ range hi hj) (rationalEq_of_eq ?_)
  exact (translates_at (permutation true) f (args p d k) y (range_at _ _ _ _ range hi) hj).eqTrans
    (congrInst2 f (tuple_relative_coset hp hg hi hj) (.eqRefl _))

theorem tuple_action_coset_sum (f : PTm 2) (y : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] inInterval t L (total p d k) z)
    (hi : Γ ⊢[PRAAx] lt i (total p d k)) (hj : Γ ⊢[PRAAx] lt j (total p d k)) :
    let m := total p d k
    let u := args p d k
    let S := matSum (moved t tupleAction) L (pairT z (pairT m u)) m
    let idx := cosetIndex t (permutation false)
    let a := cosetData (move true p d k i zero) j z u
    Γ ⊢[PRAAx] rationalEq (cell (matMul S (tupleTable f p d k y) m m m) i j)
      (sum (moved idx f) L (pairT a y)) := by
  dsimp only
  refine rationalEq_trans (matEq_at (sum_right _ _ _ _ _) hi hj) ?_
  refine rationalEq_of_eq ((matSum_at _ _ _ _ _ _ hi hj).eqTrans ?_)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hl] with [hp,ht,hi,hj] using [subst_inInterval,subst_total,subst_args,subst_move,
    subst_tupleTable,subst_cosetData,subst_pairT]
  refine rationalEq_congr (matSumCellBody_at _ _ _ _ _).eqSymm (.eqRefl _) ?_
  rw [term]
  ipra_rw [right_at] using [subst_rationalEq,subst_cell]
  exact tuple_action_coset_at f _ hp (interval_at ht hl) hi hj

#print axioms tuple_action_coset_sum

end LeanProofs.IPRA.Analysis.RationalTranslatedRank
