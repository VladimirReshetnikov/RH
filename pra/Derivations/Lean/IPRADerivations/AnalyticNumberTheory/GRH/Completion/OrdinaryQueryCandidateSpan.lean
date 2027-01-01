import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisCombinedRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCandidateSpan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPairedBranch

/-! # A lower bound on the available pivots

The paired diagram supplies the independent marked coordinates. One
nonzero class coefficient is enough to keep these coordinates in the
candidate table, even if the primary family has rank zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 64000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table_shape)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianTranslatedNonconstant (recode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadColumnBasis (combined rank_le_combined)
open SpreadColumnBasis.Short (candidate_lower)
open TerminalLiftBranchCost (target_search target_full paired_target_count)
open TerminalTraceGram renaming Data → TraceData

variable {Γ : List (Fm PTm 1)} (q : Request) (b : PTm 1) (d : TraceData 1) {h a : PTm 1}

theorem marked_le_candidates (dims : targetShape q b d) (hm : Γ ⊢[PRAAx] le one d.rows)
    (hh : Γ ⊢[PRAAx] lt h d.classes) (ha : Γ ⊢[PRAAx] lt a (liftCount b (var 0)))
    (nz : Γ ⊢[PRAAx] neg (recode (cell (projectionGrid b) h a) ≐ qzero)) :
    Γ ⊢[PRAAx] le d.coordinates (rank (candidates q b d.rows) (d.rows*d.classes) (candidateCount q b)) := by
  obtain ⟨classes,coords,rows,_⟩ := dims
  let S := q.movingInputs
  let t := movingOrder q.tailOrder
  let x := cutoffCoordinate
  rw [classes] at hh
  rw [rows] at hm
  rw [classes,coords,rows]
  exact candidate_lower _ _ (target_search S x t) (target_full S x t) hm (paired_target_count S x t) hh ha nz

theorem available_pivots (X m : PTm 1) (dims : targetShape q b d) (hm : Γ ⊢[PRAAx] le one d.rows)
    (hk : Γ ⊢[PRAAx] le d.columns d.coordinates)
    (hh : Γ ⊢[PRAAx] lt h d.classes) (ha : Γ ⊢[PRAAx] lt a (liftCount b (var 0)))
    (nz : Γ ⊢[PRAAx] neg (recode (cell (projectionGrid b) h a) ≐ qzero)) :
    let R := d.rows*d.classes
    let s := candidateCount q b
    Γ ⊢[PRAAx] le d.columns (rank (combined X (candidates q b d.rows) R m s) R (m+s)) := by
  intro R s
  refine le_trans hk (le_trans (marked_le_candidates q b d dims hm hh ha nz)
    (rank_le_combined X _ R m s ?_))
  unfold R
  rw [dims.1]
  exact table_shape _ _ _ _

#print axioms marked_le_candidates
#print axioms available_pivots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
