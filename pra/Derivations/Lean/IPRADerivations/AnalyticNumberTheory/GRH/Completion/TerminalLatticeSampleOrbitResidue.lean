import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitClassAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLevels

/-! Realize a packet family on an arbitrary number of regular orbits of the two residual matrix groups. The old payload is retained as an independent final field. The same two charts determine the class count, label count, and all three action programs. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry)
open SpreadPacketAction (Levels pairDiff pairRecover pairShift copies operator laws)
open SpreadTranslatedUnitary (action)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1)

def chart := pairT L.first (pairT L.second L.count)

def withLevels : OrbitSample s t :=
  { p with a := { p.a with classes := L.classes }
           j₀ := pred L.order
           x := pairT (chart L) p.x }

def chartReader : PTm 1 := fstT (sndT backReader)
def leftReader : PTm 1 := fstT chartReader
def rightReader : PTm 1 := fstT (sndT chartReader)
def countReader : PTm 1 := sndT (sndT chartReader)
def residueRows := copies (pairShift leftReader rightReader) countReader
def residueDiff := pairDiff leftReader rightReader
def residueRecover := pairRecover leftReader rightReader
def residueOperator := operator residueRows frontReader

def residue : OrbitSample s t := (p.withLevels L).compile residueRows

theorem read_chart :
    Γ ⊢[PRAAx] inst1 chartReader (p.withLevels L).inner ≐ chart L := by
  have e := back_at (Γ := Γ) (p.withLevels L).j₀ (p.withLevels L).d (p.withLevels L).R
    (p.withLevels L).m (p.withLevels L).key (p.withLevels L).payload
  change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] chartReader ≐ _
  simp only [chartReader,subst_fstT,subst_sndT]
  exact e.sndE.fstE

theorem residue_laws (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] laws residueRows residueDiff residueRecover
      (succ (p.withLevels L).j₀) (p.withLevels L).a.classes (p.withLevels L).inner := by
  have a := p.read_chart L (Γ := Γ)
  refine L.two_level leftReader rightReader countReader _ ?_ ?_ ?_ f
  · change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] leftReader ≐ _
    simp only [leftReader,subst_fstT]
    exact a.fstE
  · change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] rightReader ≐ _
    simp only [rightReader,subst_fstT,subst_sndT]
    exact a.sndE.fstE
  · change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] countReader ≐ _
    simp only [countReader,subst_sndT]
    exact a.sndE.sndE

theorem residue_action (f : Γ ⊢[PRAAx] L.valid)
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns (p.residue L).R)
    (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns (p.residue L).R) :
    let u := p.residue L
    Γ ⊢[PRAAx] action u.ambientPacket residueDiff residueRecover residueOperator
      (succ u.j₀) u.R u.d u.inner :=
  (p.withLevels L).class_action residueRows residueDiff residueRecover hv sq iso (p.residue_laws L f)

theorem residue_action_mem (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (sq : shape p.Q p.a.columns (p.residue L).R ∈ Ω)
    (iso : coisometry p.Q p.a.columns (p.residue L).R ∈ Ω) :
    let u := p.residue L
    action u.ambientPacket residueDiff residueRecover residueOperator (succ u.j₀) u.R u.d u.inner ∈ Ω := by
  let Δ := [L.valid,le one p.a.columns,shape p.Q p.a.columns (p.residue L).R,
    coisometry p.Q p.a.columns (p.residue L).R]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,hv,sq,iso,f])
    (p.residue_action L (get 0) (get 1) (get 2) (get 3))

#print axioms read_chart
#print axioms residue_laws
#print axioms residue_action
#print axioms residue_action_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
