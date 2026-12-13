import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionStable

/-! For regular residue samples the two level kernels may each be specified by one arbitrary seed. The actual discarded energy at every translate equals the energy tested at the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRowElimination (shape)
open SpreadInducedAction (coisometry stable)
open SpreadGreedyStack (fields target)
open SpreadPacketAction (Levels kernel labels_of_levels kernel_stable share_at)
open SpreadTranslatedTable (translate)
open SpreadProjectionPairing (orthogonal)
open SpreadGramError (removed)
open SpreadLevelScale (share)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t) (L : Levels 1)

def levelKernel (A : PTm 1) :=
  let u := p.residue L
  kernel residueRows A (succ u.j₀) u.K u.a.classes u.inner

def initialShare (A : PTm 1) :=
  let u := p.residue L
  share (removed (p.levelKernel L A) (translate u.ambientPacket u.R u.d zero u.inner) u.R u.d) u.R u.d

theorem residue_labels (f : Γ ⊢[PRAAx] L.valid) :
    Γ ⊢[PRAAx] SpreadPacketAction.labels residueDiff residueRecover (succ (p.residue L).j₀) (p.residue L).inner := by
  have a := p.read_chart L (Γ := Γ)
  refine labels_of_levels L leftReader rightReader (p.withLevels L).inner ?_ ?_ f
  · change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] leftReader ≐ _
    simp only [leftReader,subst_fstT]
    exact a.fstE
  · change Γ ⊢[PRAAx] Syn.subst ![(p.withLevels L).inner] rightReader ≐ _
    simp only [rightReader,subst_fstT,subst_sndT]
    exact a.sndE.fstE

theorem residue_stable (A : PTm 1) (f : Γ ⊢[PRAAx] L.valid)
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns (p.residue L).R)
    (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns (p.residue L).R) :
    let u := p.residue L
    Γ ⊢[PRAAx] stable residueOperator (p.levelKernel L A) (succ u.j₀) u.R u.inner := by
  let u := p.residue L
  have hm := (fields (Γ := Γ) u.j₀ u.d u.R u.m (pairT u.key u.payload)).andE₂.andE₂.andE₁
  exact kernel_stable residueRows residueDiff residueRecover frontReader A (succ u.j₀) u.K u.a.classes
    u.inner u.block_read hm (u.block_positive hv sq iso) (p.residue_laws L f) (p.residue_labels L f)

theorem share_mem (A : PTm 1) (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω) (hv : le one p.a.columns ∈ Ω)
    (sq : shape p.Q p.a.columns (p.residue L).R ∈ Ω)
    (iso : coisometry p.Q p.a.columns (p.residue L).R ∈ Ω)
    (o : orthogonal (p.levelKernel L A) (p.residue L).R ∈ Ω)
    (a : p.initialShare L A ∈ Ω) :
    (p.residue L).levelShare (p.levelKernel L A) Ω := by
  intro g hg
  let u := p.residue L
  let Δ := [L.valid,le one p.a.columns,shape p.Q p.a.columns u.R,
    coisometry p.Q p.a.columns u.R,orthogonal (p.levelKernel L A) u.R,
    p.initialShare L A,lt g (succ u.j₀)]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have use : Uses Ω Δ := by simp [Δ,u,Uses,f,hv,sq,iso,o,a,hg]
  exact close max use (share_at u.ambientPacket residueDiff residueRecover residueOperator
    (p.levelKernel L A) (succ u.j₀) u.R u.d u.inner g (get 4)
    (p.residue_action L (get 0) (get 1) (get 2) (get 3))
    (p.residue_stable L A (get 0) (get 1) (get 2) (get 3)) (get 5) (get 6))

#print axioms residue_labels
#print axioms residue_stable
#print axioms share_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
