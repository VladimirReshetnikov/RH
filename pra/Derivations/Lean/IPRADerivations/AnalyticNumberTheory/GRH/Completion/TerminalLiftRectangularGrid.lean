import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridTransition
import IPRADerivations.Analysis.Integration.Gaussian.Fillings.GaussianFillingRestrictedGrid

/-! # Reading a transition from rectangular samples

The rectangular sampling formula and restriction of the square
observation have the same code, for every choice of coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 39000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBlocks (valid tag)
open GaussianFillingExtension (embedded fits_diagram)
open GaussianFillingNode (rectangularSample sample_embedding)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (blockWidth edgeDiagram rank_step)

variable {Γ : List (Fm PTm 1)}

theorem transition_sample (s : Inputs) (x t j k : PTm 1) (G σ : PTm 2) (v b extra p xπ z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let f := fullCount s.leftModulus x
    let W := blockWidth s x t
    let D := edgeDiagram s x t j
    let Y := embedded (incoming s x t j) D f W (added x j)
    let q := edgeGrid s x t j k extra xπ
    Γ ⊢[PRAAx] transition s x t j k G σ v b extra p xπ z ≐
      rectangularSample q tag σ G (edgeCoordinates s x t j) D (edgeGroups s x t j)
        (f*W) f W v b (pw x (num 6)) p z Y (levelWidth s x t j) :=
  sample_embedding (edgeGrid s x t j k extra xπ) tag σ G (edgeCoordinates s x t j)
    (edgeGroups s x t j) (blockWidth s x t) v b (pw x (num 6)) p z (incoming_valid s x t j)
    (valid _ _ _ _ (rank_step s x t j)) (fits_diagram _ _ _ _ (rank_step s x t j))
    (incoming_aligned s x t j srcF srcG six large hj)

#print axioms transition_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
