import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingFixedSample
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridTransition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadProjection

/-! # The fixed space of a sampled transition

At the output diagram every sample preserves the flag space. This
reduces the test on the entire transition to the unweighted embedding
between diagrams, independently of the sampling parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (tag_covers assigned valid)
open GaussianFillingNode (sample_carries)
open GaussianFixedColumns (carries carries_target carries_comp)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalLiftDiagramReader (flagSpace subst_flagSpace)
open TerminalRateDiagramRows (rowProgram edgeDiagram edgeRank blockWidth rank_step)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t j : PTm 1)

def edgeProjection :=
  flagSpace (edgeDiagram s x t j) (fullCount s.leftModulus x)
    (edgeRank s x t (succ j)) (blockWidth s x t)

theorem projection_succ :
    Γ ⊢[PRAAx] incomingProjection s x t (succ j) ≐ edgeProjection s x t j := by
  unfold incomingProjection edgeProjection
  ipra_rw [incoming_succ] using [subst_flagSpace]

theorem edgeMatrix_carries (k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1) :
    let m := edgeWidth s x t j
    let P := edgeProjection s x t j
    Γ ⊢[PRAAx] carries (edgeMatrix s x t j k G σ v b extra p xπ z) P P m m := by
  let q := edgeGrid s x t j k extra xπ
  exact sample_carries q σ G (edgeCoordinates s x t j) z v b q.denominator (pw x (num 6)) p q.mesh q.span
    (valid rowProgram _ _ _ (rank_step s x t j)) (tag_covers _ _) (assigned rowProgram _ _ _ _ _)

theorem transition_carries (k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1)
    (h : Γ ⊢[PRAAx] carries (edgeEmbedding s x t j) (incomingProjection s x t j)
      (edgeProjection s x t j) (edgeWidth s x t j) (levelWidth s x t j)) :
    Γ ⊢[PRAAx] carries (transition s x t j k G σ v b extra p xπ z)
      (incomingProjection s x t j) (incomingProjection s x t (succ j))
      (levelWidth s x t (succ j)) (levelWidth s x t j) := by
  exact carries_target (projection_succ s x t j) (levelWidth_succ s x t j)
    (carries_comp (edgeMatrix_carries s x t j k G σ v b extra p xπ z) h)

#print axioms projection_succ
#print axioms edgeMatrix_carries
#print axioms transition_carries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
