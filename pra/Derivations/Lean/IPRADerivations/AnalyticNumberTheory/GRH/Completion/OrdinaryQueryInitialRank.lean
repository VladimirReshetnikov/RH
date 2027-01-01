import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisInitialGenerated
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCandidateSpan
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramFilled

/-! # Full rank from the first independent columns

Retain the ambient rows. The primary prefix is followed by the first
supplementary pivots up to the requested width. Neither family has
to span the whole ambient space. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 80000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qzero)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open GaussianTranslatedNonconstant (recode recode_congr)
open SpreadColumnBasis (combined position initial_secondary_column initial_rank_of_entries)
open OrdinaryInvolutionQueryRule (Request)
open TerminalReferenceGram (reference_shape)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} (u : ColumnChoices) (q : Request)
  (b X m r F J μ i : PTm 1) (d : TraceData 1) (y : PoolSide)

def primaryReadings (q : Request) (b X m r T : PTm 1) (d : TraceData 1) (M : PRAModel) (z : M.V) :=
  let R := d.rows*d.classes
  let s := candidateCount q b
  let B := candidates q b d.rows
  ∀ h l j, lt h d.classes ∈ theory M z → lt l d.rows ∈ theory M z →
    lt j d.columns ∈ theory M z → lt j r ∈ theory M z →
    (recode (cell T (d.rows*h+l) j) ≐
      recode (cell X (d.rows*h+l) (position X B R m s j))) ∈ theory M z

theorem initial_rank (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z) :
    let k := d.columns
    let R := d.rows*d.classes
    let s := candidateCount q b
    let B := candidates q b d.rows
    let T := u.pivotReference q b X B R m r F J μ i d y
    (rank X R m ≐ r) ∈ theory M z →
    le k (rank (combined X B R m s) R (m+s)) ∈ theory M z →
    primaryReadings q b X m r T d M z →
    (rank T R k ≐ k) ∈ theory M z := by
  intro k R s B T hr fit first
  have sy : shape T R k ∈ theory M z := by
    unfold T pivotReference
    exact of_derivation .nil (reference_shape _ _ _ _ _ _ _ _ _ _ _)
  refine initial_rank_of_entries gen hm sy hr fit first ?_
  intro h l j hh hl hj ha
  have pick := ipra_fact [hj,fit] => lt_of_lt_of_le hj fit
  have hv := ipra_fact [pick] => lt_of_lt_of_le pick (rank_le_rows _ _ _)
  have lo := ipra_fact [hr,ha] => le_congr hr.eqSymm (.eqRefl _) ha
  have ht := ipra_fact [lo,pick] => (initial_secondary_column X B R m s j lo pick).andE₂
  have e := u.pivot_read q b X B R m r F J μ i d y gen hx cover dims hm hi hh hl hj ha hv ht
  ipra_derive [e]
  exact recode_congr e

theorem rank_from_marked {h a : PTm 1} (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (dims : targetShape q b d)
    (hm : le one d.rows ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (hk : le d.columns d.coordinates ∈ theory M z) (hh : lt h d.classes ∈ theory M z)
    (ha : lt a (liftCount b (var 0)) ∈ theory M z)
    (nz : neg (recode (projectionEntry b h a) ≐ qzero) ∈ theory M z) :
    let R := d.rows*d.classes
    let T := u.pivotReference q b X (candidates q b d.rows) R m r F J μ i d y
    (rank X R m ≐ r) ∈ theory M z →
    primaryReadings q b X m r T d M z →
    (rank T R d.columns ≐ d.columns) ∈ theory M z := by
  intro R T hr
  refine u.initial_rank q b X m r F J μ i d y gen hx cover dims hm hi hr ?_
  have hc := hh
  rw [dims.1] at hc
  ipra_derive [hm,hk,hh,ha,nz,e := projection_grid_at gen hx hc ha]
  refine available_pivots q b d X m dims hm hk hh ha ?_
  exact .impI (nz.wk.impE ((recode_congr e.wk).eqSymm.eqTrans .hyp0))

#print axioms initial_rank
#print axioms rank_from_marked

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
