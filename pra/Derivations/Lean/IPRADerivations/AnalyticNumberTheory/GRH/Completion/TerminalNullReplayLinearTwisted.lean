import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationRecords

/-! Compute the charged replay coordinate after multiplication by the common factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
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

theorem twist_combine (p F S H A N : PTm 1) (w X : PTm 2)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] VectorJet.combine p (succ H) F N w (twisted p F S H A X) ≐
      liftMul p F S H A (VectorJet.combine p (succ H) F N w X) := by
  apply Prf.eqSymm
  refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [hi]
  refine .andI (.eqRefl _) ?_
  simp only [twisted_at,MinorLift.substitute_slot,Syn.shift]
  exact .eqRefl _

variable (a : FamilyNetwork 1)

def imagesAt (P b R d U z : PTm 1) :=
  let N := slotCount a.Q b
  let Y := LiftSubst.assignment (pw a.p (succ P)) a.degree R d U z N
  LiftSubst.images a.p a.degree a.S P Y (succ d) N

def twistedSlots (P b S V r A R U z : PTm 1) :=
  let X := imagesAt a P b R (traceHeightSum V r r) U z
  VectorGrid.slotValue a P b S V r (twisted a.p a.degree a.S P A X)

theorem twist_coordinate (P W b X E V G C A z l : PTm 1)
    (hp : Γ ⊢[PRAAx] prime a.p) (hb : Γ ⊢[PRAAx] le b a.N)
    (shape : Γ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (hl : Γ ⊢[PRAAx] lt l a.degree) :
    let T := records a.records E V G C a.m a.Q b
    let r := width a.records a.Q
    let S := sites T a.records a.Q
    let Y := targets T a.records a.Q
    let d := traceHeightSum Y r r
    let f := MinorBudget.total MinorBudget.chargeBody a.records W V a.Q
    Γ ⊢[PRAAx] entry (twistedSlots a P b S Y r A (network a P W b X) (volume a.Q b a.m) z) l ≐
      rem (pw a.p f * entry (liftMul a.p a.degree a.S P A
        (ReplaySource.rawValue a P T b (inputs a P b X d z))) l) (pw a.p (succ P)) := by
  intro T r S Y d f
  have hF := a.positive hp
  let R := network a P W b X
  let U := volume a.Q b a.m
  let y := inputs a P b X d z
  let L := LiftSubst.assignment (pw a.p (succ P)) a.degree R d U z (slotCount a.Q b)
  have layout := ReplaySource.stacked_layout a.records E V G C a.m a.Q b shape
  have e := slot a.p a.degree a.S P L a.Q b S Y r hp hF layout
  unfold L R U at e
  ipra_rw [network_assignment a P W b X d z hp hF] at e using [ReplaySource.subst_filling]
  refine (entry_congr (twist_combine a.p a.degree a.S P A (slotTerms b S Y r)
    (slotScalar b S Y r) (imagesAt a P b R d U z) hp hF) (.eqRefl l)).eqTrans ?_
  refine (entry_congr (HeckeColengthResidueAlgebra.product_congr _ _ _ (.eqRefl A) e)
    (.eqRefl l)).eqTrans ?_
  exact lift_scale_right_at a.p a.degree a.S P A _ _ _ l hp hF hl
    (ReplaySource.record_replay a P W E V G C a.m b y hp hb shape)

#print axioms twist_combine
#print axioms twist_coordinate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
