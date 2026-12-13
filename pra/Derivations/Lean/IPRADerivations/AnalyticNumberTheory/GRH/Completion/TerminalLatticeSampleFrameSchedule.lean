import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePick

/-! Choose the observation and solver denominators from the
fixed input and an independent reference frame. The inverse
height of that frame is computed before sampling. -/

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

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r Y K J : PTm 1)

def errorAt := entryLoss a (radius a.generator a.degree) (divisor (gap a.generator a.degree))
  (limit a.generator a.degree L) K J

def capAt := entryCap a (limit a.generator a.degree L) K J

def targetAt := frameDemand (fixed a L r) Y (errorAt a L K J) (capAt a L K J)

def resolutionAt := resolution (divisor (gap a.generator a.degree)) (targetAt a L r Y K J)

def accuracyAt :=
  let H := radius a.generator a.degree
  let Q := divisor (gap a.generator a.degree)
  succ (TerminalGeneratorSchedule.charge a.degree H Q (targetAt a L r Y K J))

def frameGrid := mesh a.generator a.degree L (accuracyAt a L r Y K J)

def demandAt := TerminalGeneratorProduct.demand a.degree
  (radius a.generator a.degree) (divisor (gap a.generator a.degree)) (resolutionAt a L r Y K J)

def solverAt :=
  let f := fixed a L r
  demandAt a L r Y K J + inverseMesh f (frameCap f Y)

def solverIndex (u i : PTm 1) :=
  pick (observed a.generator a.degree u) ((fixed a L r).sampleList (solverAt a L r Y K J))
    a.degree (resolutionAt a L r Y K J) i

private theorem same_roots {A F m : PTm 1} (S : PTm 1)
    (e : Γ ⊢[PRAAx] TerminalTraceGenerator.relation A m ≐ F) :
    Γ ⊢[PRAAx] TerminalGeneratorProduct.roots A m S ≐
      GaussianExactMonicSampleBounds.samples (TerminalGeneratorMonic.input F m) m S := by
  unfold TerminalGeneratorProduct.roots TerminalGeneratorProduct.polynomial
  ipra_rw [e]

theorem frame_query (u i : PTm 1) (ha : Γ ⊢[PRAAx] admissible a)
    (hu : Γ ⊢[PRAAx] le (frameGrid a L r Y K J) u) (hi : Γ ⊢[PRAAx] lt i a.degree) :
    let j := solverIndex a L r Y K J u i
    let z := entry ((fixed a L r).sampleList (solverAt a L r Y K J)) j
    Γ ⊢[PRAAx] lt j a.degree ⋏ query (observed a.generator a.degree u) a.degree
      (radius a.generator a.degree) (divisor (gap a.generator a.degree))
      (accuracyAt a L r Y K J) i z (resolutionAt a L r Y K J) := by
  unfold admissible at ha
  ipra_rcases ha as ⟨hm,int,rank⟩
  let D := accuracyAt a L r Y K J
  let S := solverAt a L r Y K J
  have hd : Γ ⊢[PRAAx] le one D := Common.one_le_succ _
  have h := generator _ _ D u hm int rank hd (le_trans (le_add_right _ _) hu)
  have eq := (exact_at _ _ L D u zero hm int rank hu).andE₁
  exact choose_root _ _ _ _ _ D (targetAt a L r Y K J) S i h
    (le_succ_self _) (le_add_right _ _) (same_roots S eq) hi

#print axioms frame_query

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
