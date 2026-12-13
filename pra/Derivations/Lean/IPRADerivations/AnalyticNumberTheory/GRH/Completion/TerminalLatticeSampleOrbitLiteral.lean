import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralLibrary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralCell

/-! Install the source program and its three pool labels before computing the final mesh. The old library is extended, and the payload stores its old length information and amplitude. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels)
open SpreadPacketLiteral (seed reads labels available)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1}

def literalData : PTm 1 := sndT (sndT backReader)
def zeroReader : PTm 1 := literal (fstT literalData) zero zero
def oneReader : PTm 1 := literal (fstT literalData) one zero
def amplitudeReader : PTm 1 := literal (fstT literalData) (sndT literalData) zero

def literalSeed (p : OrbitSample s t) (B : PTm 1) : OrbitSample s t :=
  {p with P := seed frontReader zeroReader oneReader amplitudeReader
          x := pairT p.L₀ B
          L₀ := library p.L₀ p.a.degree B}

theorem pointers (y L B : PTm 1)
    (e : Γ ⊢[PRAAx] inst1 literalData y ≐ pairT L B) :
    Γ ⊢[PRAAx] inst1 zeroReader y ≐ literal L zero zero ⋏
      inst1 oneReader y ≐ literal L one zero ⋏ inst1 amplitudeReader y ≐ literal L B zero := by
  have f : Γ ⊢[PRAAx] fstT (inst1 literalData y) ≐ L := e.fstE
  have a : Γ ⊢[PRAAx] sndT (inst1 literalData y) ≐ B := e.sndE
  unfold inst1 zeroReader oneReader amplitudeReader
  simp only [subst_literal,subst_fstT,subst_sndT,PTm.subst_zero,one,PTm.subst_succ]
  unfold inst1 at f a
  ipra_rw [f,a] using [subst_literal]
  exact .andI (.eqRefl _) (.andI (.eqRefl _) (.eqRefl _))

theorem literal_reads (p : OrbitSample s t) (L : Levels 1) (D R B : PTm 1)
    (hi : Γ ⊢[PRAAx] lt p.i p.a.degree) (hb : Γ ⊢[PRAAx] le one B) :
    let u := (p.literalSeed B).reflectedSample L D R
    Γ ⊢[PRAAx] reads zeroReader oneReader amplitudeReader u.W u.a.degree u.i u.inner B := by
  intro u
  have e : Γ ⊢[PRAAx] inst1 backReader u.inner ≐ u.payload :=
    back_at u.j₀ u.d u.R u.m u.key u.payload
  have data : Γ ⊢[PRAAx] inst1 literalData u.inner ≐ pairT p.L₀ B := by
    unfold inst1 literalData
    simp only [subst_sndT]
    exact e.sndE.sndE
  have h := pointers _ _ _ data
  unfold reads
  ipra_rw [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂] using [SpreadPacketLiteral.subst_labels]
  exact available u.a.generator p.a.degree p.L₀ u.N B u.u p.i hi hb

#print axioms pointers
#print axioms literal_reads

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
