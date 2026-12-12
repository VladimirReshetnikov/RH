import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.RationalOriginalAnnihilator
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRankRowBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics

/-! The least free column is the leading coordinate of the computed
annihilator. Every later pivot row was still unused when that free
column was processed. Its entry there remains zero through elimination. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.Analysis.RationalAnnihilatorLeading

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalAnnihilatorVector (finalHistory finalMatrix freeColumn)
open GaussianRationalEliminationLoop (matrix history history_previous)
open GaussianRationalEliminationPivotColumns (previous_column_value)
open GaussianRationalEliminationTagProfile (fresh_tag)
open GaussianRationalEliminationUnmarkedRows (prefix_zero_rows row_zero_at)
open GaussianRationalFreeColumnVector (pivotRow)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (negative_recode negative_as_minusOne)
open GaussianRationalPivotSearch (unmarked)
open GaussianRationalRankNullityCriterion (positive_tag_row tag_row_bound)
open GaussianRationalRowElimination (shape pivot)
open RationalGaussianEmbedding (scalarZero)
open RationalOriginalAnnihilator (free vector deficit certificate)
open RationalRowSpanGaussianEmbedding (matrix_shape real_vector_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem unused (A R N c r : PTm n)
    (h : Γ ⊢[PRAAx] entry (history A R N (succ c)) c ≐ succ r) :
    Γ ⊢[PRAAx] unmarked (history A R N c) c r := by
  have nz : Γ ⊢[PRAAx] neg (entry (history A R N (succ c)) c ≐ zero) :=
    .impI (succ_ne_zero (h.wk.eqSymm.eqTrans Prf.hyp0))
  unfold unmarked
  ipra_enter [hi,he] with [h,nz]
  exact (fresh_tag _ _ _ _ _ hi nz).impE (he.eqTrans h.eqSymm)

private def lower (A R N r d j c : PTm n) :=
  le c N ⟶ lt j c ⟶ entry (history A R N c) j ≐ succ r ⟶ pivot (matrix A R N c) r d ≐ qzero
ipra_subst lower

private theorem advance (A R N r d j c : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N) (hr : Γ ⊢[PRAAx] lt r R)
    (hd : Γ ⊢[PRAAx] lt d j) (old : Γ ⊢[PRAAx] lower A R N r d j c) :
    Γ ⊢[PRAAx] lower A R N r d j (succ c) := by
  unfold lower
  ipra_enter [hc,hj,tag] with [hA,hr,hd,old]
  have dc := lt_of_lt_of_le hd (Order.le_of_lt_succ hj)
  have bound := le_trans (le_succ_self c) hc
  refine (previous_column_value _ _ _ _ _ _ hA hc dc hr).eqTrans ?_
  ipra_cases (lt_succ_cases hj) as [prev,last] with [tag,old,bound,hA,dc,hr]
  · exact ((old.impE bound).impE prev).impE ((history_previous _ _ _ _ _ prev).eqSymm.eqTrans tag)
  · have hu := unused A R N c r ((entry_congr (.eqRefl _) last.eqSymm).eqTrans tag)
    exact row_zero_at _ _ _ _ _ _ (prefix_zero_rows _ _ _ _ hA bound) hr hu dc

theorem before_pivot (A R N r d j : PTm n)
    (hA : Γ ⊢[PRAAx] shape A R N) (hr : Γ ⊢[PRAAx] lt r R)
    (hd : Γ ⊢[PRAAx] lt d j) (hj : Γ ⊢[PRAAx] lt j N)
    (tag : Γ ⊢[PRAAx] entry (finalHistory A R N) j ≐ succ r) :
    Γ ⊢[PRAAx] pivot (finalMatrix A R N) r d ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (lower (Syn.shift A) (Syn.shift R) (Syn.shift N)
      (Syn.shift r) (Syn.shift d) (Syn.shift j) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,lt_QF _ _,trivial,trivial⟩) [subst_lower]
    · exact .impI (.impI (lt_zero_absurd _ Prf.hyp0))
    · ipra_step [ih] with [hA,hr,hd]
      exact advance _ _ _ _ _ _ _ hA hr hd ih
  ipra_elim all at N with [le_refl N,hj,tag] using [lower,finalMatrix,finalHistory]

theorem trailing (A R N j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hd : Γ ⊢[PRAAx] lt (freeColumn A R N) j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (GaussianRationalAnnihilatorVector.vector A R N) j ≐ qzero := by
  let H := finalHistory A R N
  let E := finalMatrix A R N
  let d := freeColumn A R N
  have ne : Γ ⊢[PRAAx] neg (j ≐ d) := .impI (le_lt_absurd _ (le_congr Prf.hyp0.eqSymm (.eqRefl d) (le_refl d)) hd.wk)
  refine (entry_congr (GaussianRationalFreeColumnVector.program_at E H N d) (.eqRefl j)).eqTrans ?_
  ipra_by_cases h : entry H j ≐ zero with *
  · exact GaussianRationalFreeColumnVector.free_entry _ _ _ _ _ hj ne h
  have hz := before_pivot A R N (pivotRow H j) d j hA (tag_row_bound _ _ _ _ hj h) hd hj
    (positive_tag_row H j h)
  refine (GaussianRationalFreeColumnVector.pivot_entry E H N d j hj ne h).eqTrans ?_
  exact (negative_recode _).eqSymm.eqTrans ((GaussianInverseBinomialRows.negative_congr hz).eqTrans
    ((negative_as_minusOne qzero).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_right _)))

theorem after_free (A R N j : PTm n)
    (hd : Γ ⊢[PRAAx] lt (free A R N) j) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (vector A R N) j ≐ scalarZero :=
  (real_vector_lookup _ _ j hj).eqTrans
    ((congrFst (trailing _ _ _ j (matrix_shape A R N) hd hj)).eqTrans RationalGaussianRealPart.real_zero)

theorem wide (A m : PTm n) :
    Γ ⊢[PRAAx] certificate A m (succ m) (vector A m (succ m)) (free A m (succ m)) :=
  RationalOriginalAnnihilator.certificate_of_deficit _ _ _
    ((succ_monus_succ _ _).eqTrans (GaussianRationalRankRowBound.rank_le_rows _ _ _))

#print axioms after_free
#print axioms wide

end LeanProofs.IPRA.Analysis.RationalAnnihilatorLeading
