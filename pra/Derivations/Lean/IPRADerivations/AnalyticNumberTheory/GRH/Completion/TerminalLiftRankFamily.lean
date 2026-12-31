import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftFactorMatrices
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftMaximalCover

/-! # Common data for all ranks at the selected level

The cutoff estimates and the two matrix pairs are independent of the
stage and of the prefix used to enumerate points. They can therefore
be specialized at the original input before either index is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (threeMarks)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryMovingTrace (FamilyBounds rankInput rankValue rankCount family_of_rank_data)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadRamifiedIndex (firstLevelPrime secondLevelPrime)
open TerminalGainArchCofinal (level)
open TerminalRateSelected (certified)

def selectedRankData (s : Inputs) (X t J : PTm 1) :=
  OrdinaryMovingTrace.rankData s.twist X (firstLevelPrime s X t) (secondLevelPrime s X t)
    (level s X t J) (principalFactor s X t).action (principalFactor s X t).bar
    (extraFactor s X t J).action (extraFactor s X t J).bar

theorem selected_rank_data {Γ : List (Fm PTm 1)} (s : Inputs) (X t w J : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (cert : Γ ⊢[PRAAx] certified s X t w J) :
    Γ ⊢[PRAAx] selectedRankData s X t J := by
  ipra_rcases ordinary_bounds s X t zero orig srcF srcG large (zero_le _) as ⟨hx,hd,hp,hf,_⟩
  have bits := modulus_bits s X t w J srcF srcG large cert
  have m := selected_matrices s X t w J orig res cert
  unfold selectedMatrices at m
  ipra_rcases m as ⟨_,_,_,_,ab,cd,_,_⟩
  exact ipra_and [res,hx,hd,hp,hf,bits,ab,cd]

def rankLevelProgram (s : Inputs) (X t J : PTm 1) :=
  OrdinaryMovingTrace.rankLevel X (firstLevelPrime s X t) (secondLevelPrime s X t)
    (level s X t J) (principalFactor s X t).bar (extraFactor s X t J).bar

theorem selected_family {M : PRAModel} {x : M.V} {s : Inputs} {X t J : PTm 1}
    (y : PTm 1) (h : selectedRankData s X t J ∈ theory M (M.tm.eval y ![x])) :
    FamilyBounds M x (.rows threeMarks) (rankInput s.twist) (rankInput X) rankValue
      (rankLevelProgram s X t J) (inst1 (rankCount X) y) y := by
  unfold selectedRankData at h
  exact family_of_rank_data (x := x) y h

#print axioms selected_rank_data
#print axioms selected_family

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
