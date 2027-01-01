import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadTransition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeInclusions

/-! # Reading the fixed matrices of an edge from its profile

The profile is shared by all paths and contains no generator sample
or variable mesh. Indexing it gives both dimensions of the inclusion
and the inclusion itself. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 51000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (subst_diagram)
open GaussianFillingExtension (embedding subst_embedding)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (input)
open TerminalGainArchLiftDiagrams (laterColumns subst_laterColumns)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (diagramAt profile width width_at subst_width slots rank subst_slots
  subst_count subst_diagramAt)
open TerminalRateDiagramRows (rowProgram)

variable {n : ℕ}

def edgeInclusion (j y : PTm n) :=
  let A := diagramAt rowProgram (monus j one) j y
  let D := diagramAt rowProgram j (succ j) y
  let B := sel (eqb j zero) zero (laterColumns (fstT (sndT (sndT y))))
  embedding A D (TerminalLiftDiagramReader.count y) (slots y) B

ipra_subst edgeInclusion [subst_embedding,subst_diagramAt,subst_count,subst_slots,sel,subst_laterColumns,one]

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def edgeProfile :=
  let d := data s x t one zero
  profile (fullCount s.leftModulus x) (totalPlaceCount x) (length d.places)
    d.rank (auxiliaryRank x) (x*d.base) d.base (offWeight x d.far d.base)

theorem edgeInclusion_at (j : PTm 1) :
    Γ ⊢[PRAAx] edgeInclusion j (edgeProfile s x t) ≐ edgeEmbedding s x t j := by
  dsimp only [edgeInclusion,edgeProfile,diagramAt,TerminalLiftDiagramReader.count,rank,slots,profile,input]
  with_reducible ipra_pair_simp using [subst_embedding,subst_diagram,subst_finalRank,sel,subst_laterColumns]
  exact .eqRefl _

theorem profile_width (j : PTm 1) :
    Γ ⊢[PRAAx] width rowProgram j (edgeProfile s x t) ≐ levelWidth s x t j :=
  width_at rowProgram _ _ _ _ _ _ _ _ j

theorem profile_next (j : PTm 1) :
    Γ ⊢[PRAAx] width rowProgram (succ j) (edgeProfile s x t) ≐ edgeWidth s x t j :=
  (profile_width s x t (succ j)).eqTrans (levelWidth_succ s x t j)

#print axioms subst_edgeInclusion
#print axioms edgeInclusion_at
#print axioms profile_width
#print axioms profile_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
