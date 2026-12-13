import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameSchedule

/-! Apply the single-label comparison to the fixed algebraic
blocks. Recovery of both source families takes place on the
same list of observations. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalGeneratorProjection (query)
open TerminalGeneratorSchedule (traces resolution)
open TerminalGeneratorProduct (pick)
open TerminalGeneratorGap (divisor)
open TerminalLatticeSource (observed radius gap)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorFilling (rect subst_rect)
open TerminalCrossStack (stack subst_stack)
open private pass from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFixed

variable {Γ : List (Fm PTm 1)}

private theorem change_block (left : Bool) (d b k z Y E B R : PTm 1) {P Q : PTm 1}
    (e : Γ ⊢[PRAAx] P ≐ Q) (h : Γ ⊢[PRAAx] rect (stack left P d b k z) Y b k E B R) :
    Γ ⊢[PRAAx] rect (stack left Q d b k z) Y b k E B R := by
  ipra_rw [e.eqSymm] using [subst_rect,subst_stack]
  exact h

variable (a : Data 1) (L r Y K J : PTm 1)

theorem frame_readings (u i : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le (frameGrid a L r Y K J) u)
    (p : Γ ⊢[PRAAx] pairFits (compile a L r u) r i Y J (resolutionAt a L r Y K J)) :
    let j := solverIndex a L r Y K J u i
    let z := entry ((fixed a L r).sampleList (solverAt a L r Y K J)) j
    Γ ⊢[PRAAx] lt j a.degree ⋏
      aligned (fixed a L r) Y (errorAt a L K J) (capAt a L K J) (resolutionAt a L r Y K J) z := by
  have q := frame_query a L r Y K J u i ha hu hi
  let D := accuracyAt a L r Y K J
  let d := compile a L r u
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rk⟩
  have w := pool_ready a.generator a.degree L D u (limit a.generator a.degree L)
    hm int rk (Common.one_le_succ _) hu (le_refl _)
  have exacts := faithful_pool _ _ L D u hm int rk hu
  have supplied (P : PTm 1) := family_sources _ _ _ _ _ P a.classes a.coordinates a.columns
    a.group a.support r w
  have l := at_label d r i Y _ _ _ D _ _ K J q.andE₂ hb hx hr hf
    (supplied a.conjugate) (supplied a.original) p
  have eq (P : PTm 1) := pass a (family_eq _ _ _ _ P a.classes a.coordinates a.columns
    a.group a.support r exacts)
  exact .andI q.andE₁ (.andI (change_block true _ _ _ _ _ _ _ _ (eq a.conjugate) l.andE₁)
    (change_block false _ _ _ _ _ _ _ _ (eq a.original) l.andE₂))

#print axioms frame_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
