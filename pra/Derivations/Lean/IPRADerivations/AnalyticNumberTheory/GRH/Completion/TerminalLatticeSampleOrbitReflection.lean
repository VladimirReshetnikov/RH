import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionCompression

/-! A regular residue sample with an explicit coisometry. The class width of the retained sample is D. The generator A determines the reflection before row selection. The unchanged packet table uses the recomputed inner request. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry stable)
open SpreadGreedyStack (fields)
open SpreadOrthogonalProjector (gram)
open SpreadPacketAction (Levels stable_of_fixed)
open SpreadPacketProjection (compression compression_shape compression_rows compression_fixed)

variable {Γ : List (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1)

def resized : OrbitSample s t :=
  {p with a := {p.a with columns := D*L.classes}}

def reflected : OrbitSample s t :=
  let b := p.resized L D
  let u := b.residue L
  {b with Q := compression residueRows A (succ u.j₀) D u.K u.a.classes u.inner}

def reflectedSample : OrbitSample s t := (p.reflected L D A).residue L

theorem reflected_columns (f : Γ ⊢[PRAAx] L.valid) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (p.reflectedSample L D A).a.columns :=
  Common.one_le_mul D L.classes hd (Common.one_le_mul L.count L.order f.andE₂.andE₂ (L.positive f))

theorem reflected_shape :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] shape u.Q u.a.columns u.R :=
  compression_shape residueRows A _ D _ _ _

theorem reflected_rows (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K) :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] coisometry u.Q u.a.columns u.R :=
  compression_rows residueRows A _ D _ _ _ hd h

theorem reflected_stable (f : Γ ⊢[PRAAx] L.valid)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K) :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] stable residueOperator (gram u.Q u.a.columns u.R) (succ u.j₀) u.R u.inner := by
  intro u
  let b := p.reflected L D A
  have hm := (fields (Γ := Γ) u.j₀ u.d u.R u.m (pairT u.key u.payload)).andE₂.andE₂.andE₁
  have a := b.residue_laws L f
  exact stable_of_fixed residueRows residueDiff residueRecover frontReader _ _ u.K u.a.classes
    u.inner u.block_read hm (le_trans hd h) a
    (compression_fixed residueRows residueDiff residueRecover A _ D u.K u.a.classes u.inner hd h a
      (b.residue_labels L f))

#print axioms reflected_columns
#print axioms reflected_shape
#print axioms reflected_rows
#print axioms reflected_stable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
