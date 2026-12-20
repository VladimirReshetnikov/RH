import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayCombination
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySample

/-! For the cleared estimate it suffices to expand the original detecting coordinate as a combination of admissible jets at just one precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FrameData 1)
    (hp : prime a.p ∈ theory M x) (h : a.family.valid ∈ theory M x)
    (hm : le a.family.rank a.m ∈ theory M x)
    (hN : le (horizon a.family.shape) a.N ∈ theory M x) (hQ : le one a.Q ∈ theory M x)
    (R i : PTm 1) (hi : lt i a.family.size ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include hp h hm hN hQ hi hq

theorem replay_estimate (D I C d cost w : PTm 1)
    (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (limited : a.limited ∈ theory M x)
    (jets :
      let u := a.shift D I d w
      let l := a.family.detection a.p a.J u R i
      JetCombination (theory M x) a.p (rowOrder a.p u R i) d cost (denominatorOf (entry R i))
        (entry (a.replaySample u R i) l)) :
    clearedEstimate a.p a.J D I C d cost w a.fees (entry R i) ∈ theory M x := by
  let u := a.shift D I d w
  have use := ipra_uses [hp, h, hm, hN, hQ, hi, hq]
  have live := of_derivation use (a.replay_live (item use 0) (item use 1) (item use 2)
    (item use 3) (item use 4) u R i (item use 5) (item use 6))
  obtain ⟨z,jet,hz⟩ := JetCombination.live_jet hp jets live.2
  have order := order_of_expansion a.p (zabs (numeratorOf (entry R i))) u d cost _ z hp hq hz jet
  have data := ipra_uses [hp, hs, perm, limited, order]
  exact of_derivation data (recover_price a.p a.J D I C d cost w a.cost a.fees (entry R i)
    (item data 0) (item data 1) (a.price (item data 0) (item data 2) (item data 3)) (item data 4))

#print axioms replay_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
