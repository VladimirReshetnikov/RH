import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniformSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchFlag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramMarking

/-! # Computed bases at the last branching step

The paired copies of the two diagrams have the same ambient rows
as the originals. The marking search computes their coordinate
dimensions and full rank expansions independently. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianFillingAction (paired paired_count paired_valid)
open GaussianFillingBlocks (tag)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SourceCoefficientReductionSearch (searchResult)
open SourceCoefficientReductionUniformFibres (diagram_search)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalLiftCredit (levelWidth incoming_valid)
open TerminalRateDiagramRows (edgeRank blockWidth rowProgram)
open TerminalReferenceGram (full full_of_search)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def pairedSource :=
  paired tag (lastDiagram s x t) (slots s x t) (edgeRank s x t (nearRank x)) (blockWidth s x t)

def pairedTarget :=
  paired tag (targetDiagram s x t) (slots s x t) (pred (edgeRank s x t (nearRank x))) (blockWidth s x t)

theorem paired_source_count :
    Γ ⊢[PRAAx] retainedFillingCount (pairedSource s x t) (slots s x t) ≐
      levelWidth s x t (nearRank x) := paired_count tag _ _ _ _

theorem paired_target_count :
    Γ ⊢[PRAAx] retainedFillingCount (pairedTarget s x t) (slots s x t) ≐ targetWidth s x t :=
  paired_count tag _ _ _ _

theorem source_search : Γ ⊢[PRAAx] searchResult (pairedSource s x t) (slots s x t) :=
  diagram_search rowProgram _ _ _ _ _ (incoming_valid s x t (nearRank x))

theorem target_search : Γ ⊢[PRAAx] searchResult (pairedTarget s x t) (slots s x t) :=
  diagram_search lowerProgram _ _ _ _ _ (target_valid s x t)

theorem source_full : Γ ⊢[PRAAx] full (pairedSource s x t) (slots s x t) :=
  full_of_search _ _ (paired_valid tag _ _ (incoming_valid s x t (nearRank x))) (source_search s x t)

theorem target_full : Γ ⊢[PRAAx] full (pairedTarget s x t) (slots s x t) :=
  full_of_search _ _ (paired_valid tag _ _ (target_valid s x t)) (target_search s x t)

#print axioms paired_source_count
#print axioms paired_target_count
#print axioms source_search
#print axioms target_search
#print axioms source_full
#print axioms target_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
