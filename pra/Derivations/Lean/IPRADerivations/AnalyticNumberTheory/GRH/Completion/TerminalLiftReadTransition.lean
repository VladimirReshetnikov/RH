import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSampleProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftReadShape
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftRectangularGrid

/-! # The transition program on the paid input

The program receives the two consecutive class labels with the edge
index. Its controls may depend on this pair and on the observation.
The width program and transition use the same diagram data. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 43000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingAction (subst_coordinateCount)
open GaussianFillingBlocks (subst_diagram subst_groups)
open GaussianFillingExtension (subst_embedded)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces totalPlaceCount)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open TerminalFillingProductAction (subst_retainedFillingCount)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchDiagramPrograms (input)
open TerminalGainArchLiftDiagrams (subst_laterColumns)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (jet jet_at run profile read_x read_profile controls subst_sample
  diagramAt width slots rank)
open TerminalLiftPayload.Family (observationInput)
open TerminalRateDiagramRows (rowProgram)
open TerminalRateDirection (periodAt)

variable {Γ : List (Fm PTm 1)}

def jetProgram (G perm choose : PTm 2) := jet rowProgram G perm choose

theorem run_transition (s : Inputs) (x t j k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let d := data s x t one zero
    let y := profile (fullCount s.leftModulus x) (totalPlaceCount x) (length d.places)
      d.rank (auxiliaryRank x) (x*d.base) d.base (offWeight x d.far d.base)
    Γ ⊢[PRAAx] run rowProgram G σ j x y k v b extra p xπ z ≐
      transition s x t j k G σ v b extra p xπ z := by
  refine Prf.eqTrans ?_ (transition_sample s x t j k G σ v b extra p xπ z srcF srcG six large hj).eqSymm
  dsimp only [run,width,diagramAt,TerminalLiftDiagramReader.count,rank,slots,profile,input]
  with_reducible ipra_pair_simp using [subst_sample,subst_embedded,subst_coordinateCount,subst_groups,subst_diagram,
    subst_retainedFillingCount,subst_finalRank,sel,subst_laterColumns]
  exact .eqRefl _

theorem jet_read (s : Inputs) (x t B I M L j T a J D l q h U w : PTm 1)
    (G σ choose : PTm 2) (edge k v b extra p xπ z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts)
    (index : Γ ⊢[PRAAx] fstT edge ≐ j) :
    let y := (adjusted s x t B I M L).y
    let o := observationInput T a x J D y l q h U w
    (Γ ⊢[PRAAx] inst2 choose edge o ≐ controls k v b extra p xπ z) →
    (Γ ⊢[PRAAx] inst2 (jetProgram G σ choose) edge o ≐ transition s x t j k G σ v b extra p xπ z) := by
  intro y o c
  let d := data s x t B zero
  let P := adjusted s x t B I M L
  have split := (TerminalGainArchPlacePartition.cofinal s x t large srcF.andE₁ six).andE₂
  have hy := read_profile T a x J D d.rank (auxiliaryRank x) (x*d.base) d.base
    (offWeight x d.far d.base) M L P.E (periodAt s x t I M L + extraPeriod s x L) l q h U w split
  exact (jet_at index (read_x T a x J D y l q h U w) hy c).eqTrans
    (run_transition s x t j k G σ v b extra p xπ z srcF srcG six large hj)

#print axioms run_transition
#print axioms jet_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
