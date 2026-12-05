import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankNullityCriterion
import IPRADerivations.Analysis.RationalArithmetic.Spans.GaussianRationalRowSpan

/-!
# Spanning every vector when all columns have pivots

For each reduced row, read the target coordinate at the row's computed
pivot column. The tagged pivot columns make the resulting combination
equal to the target coordinate by coordinate.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRationalFullReducedSpan

open_ipra
open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalRowElimination (pivot shape)
open GaussianRationalRowSpan (columnBody columnData combinationAt witness)
open GaussianRationalEliminationTagProfile (rowColumn row_column_at)
open GaussianRationalFreeColumnVector (pivotRow)
open GaussianRationalRankNullityCriterion (rank finalMatrix finalHistory positive_tag_row tag_row_bound
  count_full_marked reader reader_at subst_finalMatrix subst_finalHistory)
open GaussianRationalPivotHistoryCount (allMarked allMarked_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weight (A R N v i : PTm n) : PTm n := entry v (rowColumn A R N N i)
def data (A R N v : PTm n) : PTm n := pairT A (pairT R (pairT N v))
def weightBody : PTm 2 := weight (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
  (sndT (sndT (sndT (var 1)))) (var 0)
def weights (A R N v : PTm n) : PTm n := sequence weightBody R (data A R N v)

ipra_subst weight
ipra_subst data
ipra_subst weights

theorem weight_body_at (A R N v i : PTm n) : Γ ⊢[PRAAx] inst2 weightBody i (data A R N v) ≐ weight A R N v i := by
  have tail := snd_pair (Γ := Γ) A (pairT R (pairT N v))
  have endPair := (congrSnd tail).eqTrans (snd_pair R (pairT N v))
  simp only [weightBody,inst2,subst_weight,data,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [fst_pair _ _, tail.fstE, endPair.fstE, endPair.sndE, .eqRefl _] using [subst_weight]

theorem weights_length (A R N v : PTm n) : Γ ⊢[PRAAx] length (weights A R N v) ≐ R := sequence_length _ _ _
theorem weights_lookup (A R N v i : PTm n) (hi : Γ ⊢[PRAAx] lt i R) : Γ ⊢[PRAAx]
    entry (weights A R N v) i ≐ weight A R N v i :=
  (sequence_decode weightBody hi).eqTrans (weight_body_at _ _ _ _ _)

theorem tagged_column (A R N j i : PTm n) (hA : Γ ⊢[PRAAx] shape A R N) (hj : Γ ⊢[PRAAx] lt j N)
    (hi : Γ ⊢[PRAAx] lt i R) (hn : Γ ⊢[PRAAx] neg (entry (finalHistory A R N) j ≐ ConciseIPRA.PTm.zero)) :
    Γ ⊢[PRAAx] pivot (finalMatrix A R N) i j ≐ delta (pivotRow (finalHistory A R N) j) i := by
  let h := finalHistory A R N
  let p := pivotRow h j
  have tag := positive_tag_row h j hn
  refine .orE (eq_or_ne p i) ?_ ?_
  · have matchTag : (p ≐ i) :: Γ ⊢[PRAAx] entry h j ≐ succ i := tag.wk.eqTrans (congrSucc Prf.hyp0)
    exact (GaussianRationalEliminationPivotColumns.pivot_one_at A R N N j i hA.wk (le_refl _) hj.wk hi.wk
      matchTag).eqTrans (delta_equal p i Prf.hyp0).eqSymm
  · have mismatch : neg (p ≐ i) :: Γ ⊢[PRAAx] neg (entry h j ≐ succ i) :=
      .impI (.impE Prf.hyp1 (succ_inj (tag.wk.wk.eqSymm.eqTrans Prf.hyp0)))
    exact (GaussianRationalEliminationPivotColumns.pivot_zero_at A R N N j i hA.wk (le_refl _) hj.wk hi.wk hn.wk
      mismatch).eqTrans (delta_unequal p i Prf.hyp0).eqSymm

theorem tagged_column_combination (A R N C j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hj : Γ ⊢[PRAAx] lt j N) (hn : Γ ⊢[PRAAx] neg (entry (finalHistory A R N) j ≐ ConciseIPRA.PTm.zero))
    (hp : Γ ⊢[PRAAx] lt (pivotRow (finalHistory A R N) j) R) :
    Γ ⊢[PRAAx] combinationAt (finalMatrix A R N) R C j ≐ recode (entry C (pivotRow (finalHistory A R N) j)) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded columnBody
    (GaussianRationalMatrixFiniteSums.deltaBody reader) R _ (pairT (pivotRow (finalHistory A R N) j) C) ?_).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_delta reader R _ C hp).eqTrans (by rw [reader_at]; exact .eqRefl _))
  ipra_enter [hi] with [hA, hj, hn]
  exact (GaussianRationalRowSpan.column_body_at _ _ _ (var 0)).eqTrans
    ((GaussianRationalSyntheticCoefficientValues.qmul_recode_right _ _).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (tagged_column _ _ _ _ (var 0) hA hj hi hn)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          (GaussianRationalRankNullityCriterion.reader_delta_body_at _ (var 0) _).eqSymm)))

theorem combination_coordinate (A R N v j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (h : Γ ⊢[PRAAx] allMarked (finalHistory A R N) N) (hj : Γ ⊢[PRAAx] lt j N) : Γ ⊢[PRAAx]
    combinationAt (finalMatrix A R N) R (weights A R N v) j ≐ recode (entry v j) := by
  have hn := allMarked_at (finalHistory A R N) N j h hj
  have tag := positive_tag_row (finalHistory A R N) j hn
  have hp := tag_row_bound A R N j hj hn
  exact (tagged_column_combination A R N (weights A R N v) j hA hj hn hp).eqTrans
    (recode_congr ((weights_lookup A R N v _ hp).eqTrans (entry_congr (.eqRefl v) (row_column_at A R N N _ j hj tag))))

theorem full_reduced_witness (A R N v : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hFull : Γ ⊢[PRAAx] rank A R N ≐ N) (hv : Γ ⊢[PRAAx] length v ≐ N) : Γ ⊢[PRAAx]
    witness (finalMatrix A R N) R N (weights A R N v) v := by
  have hMarked := count_full_marked (finalHistory A R N) N hFull
  refine .andI (GaussianRationalEliminationLoop.matrix_shape A R N N hA) (.andI (weights_length _ _ _ _) (.andI hv ?_))
  ipra_enter [hj] with [hA, hMarked]
  exact GaussianRationalValueEquality.equal_values_of_recode_equal _ _
    (((GaussianTranslatedNonconstant.recode_eq _ (GaussianRationalRowSpan.combination_canonical _ _ _ _ (var 0) hj)).eqTrans
      ((GaussianRationalRowSpan.combination_lookup _ _ _ _ (var 0) hj).eqTrans
        (combination_coordinate _ _ _ _ (var 0) hA hMarked hj))).eqSymm)

theorem actual_full_reduced_span_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
    (shape (var 0) (var 1) (var 2) ⟶ rank (var 0) (var 1) (var 2) ≐ var 2 ⟶ length (var 3) ≐ var 2 ⟶
      witness (finalMatrix (var 0) (var 1) (var 2)) (var 1) (var 2) (weights (var 0) (var 1) (var 2) (var 3)) (var 3)) :=
  closeUniv 4 (.impI (.impI (.impI (full_reduced_witness _ _ _ _ Prf.hyp1.wk Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianRationalFullReducedSpan
