import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayEvaluate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionFirst
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayNetwork

/-! Use the same network tables for the coupling price and the weighted determinant. Padding only needs to cover the source rank and height, with at least one site. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FrameData n)

def tableAt (H s : PTm n) :=
  replayTable a.p a.degree a.S H a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges a.N a.r s

def replaySample (u R i : PTm n) :=
  let f := a.family
  let H := rowOrder a.p u R i
  transportSum a.p a.degree a.S H (a.tableAt H zero) (rowWeights a.p H u R f.size)
    f.diagram f.marking f.fibres f.count f.size

variable (hp : Γ ⊢[PRAAx] prime a.p) (valid : Γ ⊢[PRAAx] a.family.valid)
    (hm : Γ ⊢[PRAAx] le a.family.rank a.m) (hN : Γ ⊢[PRAAx] le (horizon a.family.shape) a.N)
    (hQ : Γ ⊢[PRAAx] le one a.Q)
include hp hm hN hQ

theorem table_preserves (H : PTm n) :
    let f := a.family
    Γ ⊢[PRAAx] selectorsPreserved a.p a.degree a.S H (a.tableAt H zero)
      (kroneckerRows a.p a.J f.radix a.degree f.rank (horizon f.shape) zero) f.rank (horizon f.shape) :=
  a.first_selectors H _ hm hN hQ (replay_selectors _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (a.positive hp))

include valid

theorem sample_replay (u R i : PTm n) :
    Γ ⊢[PRAAx] a.sample u R i ≐ a.replaySample u R i :=
  evaluate_transport a.p a.degree a.S (rowOrder a.p u R i) a.J a.family.extent a.family.diagram
    a.family.fibres a.family.shape a.family.rows a.family.level a.family.rank a.family.marking a.family.size
    hp valid (a.family.marking_valid valid) a.family.extent_bound (le_add_right _ _)
    (a.label_capacity (a.covers_labels hm hN hQ)) _ (a.table_preserves hp hm hN hQ _) _

theorem replay_live (u R i : PTm n) (hi : Γ ⊢[PRAAx] lt i a.family.size)
    (hq : Γ ⊢[PRAAx] nonzero (entry R i)) :
    let l := a.family.detection a.p a.J u R i
    Γ ⊢[PRAAx] lt l a.degree ⋏
      neg (rem (entry (a.replaySample u R i) l) (pw a.p (succ (rowOrder a.p u R i))) ≐ zero) := by
  intro l
  have live := a.sample_live u R i hp valid hi hq
  have eq := entry_congr (a.sample_replay hp valid hm hN hQ u R i) (.eqRefl l)
  refine .andI live.andE₁ (.impI (live.andE₂.wk.impE ?_))
  exact (congrAp2 remF eq.wk (.eqRefl _)).eqTrans Prf.hyp0

#print axioms table_preserves
#print axioms sample_replay
#print axioms replay_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FrameData
