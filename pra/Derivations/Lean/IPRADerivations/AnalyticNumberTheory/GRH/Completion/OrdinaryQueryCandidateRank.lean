import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisGenerated
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateBank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! # Completing a primary family in the sampled reference matrix

Apply the same linear map to the primary columns and the full table
of supplementary candidates. Suppose the latter span the compressed
space. Only the selected primary readings remain to be checked on
the sampled matrix. The supplementary readings are computed. -/

set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianTranslatedNonconstant (recode recode_congr)
open SpreadColumnBasis (agree_self position secondary_column lifted_rank_of_entries)
open OrdinaryInvolutionQueryRule (Request)
open TerminalReferenceGram (reference_shape)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)
  (b X Q m r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide)

theorem rank_of_prefix (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z) :
    let k := d.columns
    let R := d.rows*d.classes
    let s := candidateCount q b
    let A := rightMap Q X k R m
    let B := rightMap Q (candidates q b d.rows) k R s
    let T := u.pivotReference q b A B k m r F J μ i d y
    (rank A k m ≐ r) ∈ theory M z →
    (rank (transpose B k s) s k ≐ k) ∈ theory M z →
    (∀ h l j, lt h d.classes ∈ theory M z → lt l d.rows ∈ theory M z →
      lt j k ∈ theory M z → lt j r ∈ theory M z →
      (recode (cell T (d.rows*h+l) j) ≐
        recode (cell X (d.rows*h+l) (position A B k m s j))) ∈ theory M z) →
    (rank T R k ≐ k) ∈ theory M z := by
  intro k R s A B T hr full first
  have sy : shape T R k ∈ theory M z := by
    unfold T pivotReference
    exact of_derivation .nil (reference_shape _ _ _ _ _ _ _ _ _ _ _)
  refine lifted_rank_of_entries (X := X) (Z := candidates q b d.rows) (Q := Q) gen hm sy hr full
    (of_derivation .nil (agree_self A k m)) (of_derivation .nil (agree_self B k s)) first ?_
  intro h l j hh hl hj ha
  have lo := ipra_fact [hr,ha] => le_congr hr.eqSymm (.eqRefl _) ha
  have ht := ipra_fact [full,lo,hj] => (secondary_column A B k m s j full lo hj).andE₂
  have e := u.pivot_read q b A B k m r F J μ i d y gen hx cover dims hm hi hh hl hj ha hj ht
  ipra_derive [e]
  exact recode_congr e

#print axioms rank_of_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
