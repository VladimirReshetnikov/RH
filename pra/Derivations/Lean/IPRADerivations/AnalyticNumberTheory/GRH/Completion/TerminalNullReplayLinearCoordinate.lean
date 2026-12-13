import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearInterface

/-! Identify each tested slot coordinate with the charged raw product on the replay inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open MinorAxis (setup)
open MinorSource (records sites targets width)
open MinorSubst (volume)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1)

theorem slot_coordinate (P W b X E V G C z l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    Γ ⊢[PRAAx] entry (atSlots a P b S Y r (network a P W b X) (volume a.Q b a.m) z) l ≐
      rem (pw a.p f * entry (ReplaySource.rawValue a P T b (inputs a P b X d z)) l)
        (pw a.p (succ P)) := by
  intro T r S Y d f
  have layout := ReplaySource.stacked_layout a.records E V G C a.m a.Q b shape
  have hF := a.positive hp
  let R := network a P W b X
  let A := LiftSubst.assignment (pw a.p (succ P)) a.degree R d (volume a.Q b a.m) z (slotCount a.Q b)
  refine (entry_congr (slot a.p a.degree a.S P A a.Q b S Y r hp hF layout) (.eqRefl l)).eqTrans ?_
  unfold A R
  ipra_rw [network_assignment a P W b X d z hp hF] using [subst_entry,ReplaySource.subst_filling]
  exact ReplaySource.record_coordinate a P W E V G C a.m b (inputs a P b X d z) l hp hb shape hl

#print axioms slot_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
