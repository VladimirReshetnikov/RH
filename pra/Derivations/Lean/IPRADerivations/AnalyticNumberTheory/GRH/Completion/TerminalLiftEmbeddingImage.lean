import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlockFront
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTransitionImage

/-! # Flag space transport across the actual lift edges

At the first edge the dimension alone changes. At a later edge the
new columns have the full incoming height by the common increase of
the three row profiles. This supplies the embedding condition for
the entire sampled transition. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel_one sel_zero)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (subst_diagram)
open GaussianFillingExtension (frontFull subst_frontFull empty_front three_front diagram_carries)
open GaussianFixedColumns (carries)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchLiftDiagrams (laterColumns)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (edgeRank edgeDiagram blockWidth rank_step rows_prepend cofinal)
open private rank_congr rows_congr from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeCoordinates

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t j : PTm 1)

theorem later_front (hk : Γ ⊢[PRAAx] le one (data s x t one zero).rank) :
    Γ ⊢[PRAAx] frontFull (edgeDiagram s x t (succ j)) (edgeRank s x t (succ j))
      (fullCount s.leftModulus x) (blockWidth s x t) (laterColumns (auxiliaryRank x)) := by
  apply three_front
  all_goals exact rows_prepend _ _ _ _ _ _ _ hk

theorem edge_front (hk : Γ ⊢[PRAAx] le one (data s x t one zero).rank) :
    Γ ⊢[PRAAx] frontFull (edgeDiagram s x t j) (edgeRank s x t j)
      (fullCount s.leftModulus x) (blockWidth s x t) (added x j) := by
  unfold added
  ipra_cases (eq_or_ne j zero) as [first,later] with [hk]
  · ipra_rw [sel_one (eqb_of_eq first)] using [subst_frontFull]
    exact empty_front _ _ _ _
  · have step := (eq_monus_one_add_one later).eqTrans (succ_eq_add_one _).eqSymm
    unfold edgeDiagram
    ipra_rw [sel_zero (eqb_of_ne later),rank_congr s x t step,rank_congr s x t (congrSucc step),
      rows_congr s x t step] using [subst_frontFull,subst_diagram]
    exact later_front s x t (monus j one) hk

variable (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)

include srcF srcG six large hj

theorem embedding_carries :
    Γ ⊢[PRAAx] carries (edgeEmbedding s x t j) (incomingProjection s x t j)
      (edgeProjection s x t j) (edgeWidth s x t j) (levelWidth s x t j) := by
  have hk := (cofinal s x t one zero zero zero srcF srcG six large (le_refl one)).andE₂.andE₂.andE₂.andE₁
  have before : Γ ⊢[PRAAx] le (edgeRank s x t (monus j one)) (edgeRank s x t j) :=
    add_le_add₂ (le_refl _) (mul_le_mul_right _ (Common.monus_le_self j one))
  exact diagram_carries before (rank_step s x t j) (incoming_aligned s x t j srcF srcG six large hj)
    (edge_front s x t j hk)

theorem sampled_transition_carries (k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1) :
    Γ ⊢[PRAAx] carries (transition s x t j k G σ v b extra p xπ z)
      (incomingProjection s x t j) (incomingProjection s x t (succ j))
      (levelWidth s x t (succ j)) (levelWidth s x t j) :=
  transition_carries s x t j k G σ v b extra p xπ z
    (embedding_carries s x t j srcF srcG six large hj)

#print axioms later_front
#print axioms edge_front
#print axioms embedding_carries
#print axioms sampled_transition_carries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
