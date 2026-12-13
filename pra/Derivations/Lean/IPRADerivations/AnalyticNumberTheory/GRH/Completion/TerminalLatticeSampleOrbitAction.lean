import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitMoments

/-! It suffices to test the original packet program on the inner request. Its layout and the positive outer width follow from the sample itself and the elementary size tests. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadInducedAction (index operator)
open SpreadGreedyStack (fields rankBody)
open SpreadRamifiedBudget (accuracy)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def originalTests (perm inv U : PTm 2) (h w : PTm 1) :=
  let b := TerminalJoinNearBound.base s cutoffCoordinate t
  le one p.a.columns ⋏ le one p.c ⋏ le p.f b ⋏ le (pw b (num 9)) (succ p.z) ⋏
    SpreadInducedRequest.tests (packetProgram p.P frontReader) perm inv U p.Q
      (succ p.j₀) p.a.columns p.R p.d p.inner (accuracy b) h w

theorem prefix_of_original (perm inv U : PTm 2) (h w : PTm 1)
    (a : Γ ⊢[PRAAx] p.originalTests perm inv U h w) :
    Γ ⊢[PRAAx] p.prefixTests (index backReader perm) (index backReader inv)
      (operator backReader frontReader U) (h+h+w) := by
  unfold originalTests at a
  ipra_rcases a as ⟨hv,hc,hf,level,raw⟩
  have hh : Γ ⊢[PRAAx] le one h := raw.andE₁
  have pos := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ p.z) p.f)
  have outside := fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request
  have inside := fields (Γ := Γ) p.j₀ p.d p.R p.m (pairT p.key p.payload)
  have lay := packed_layout (Γ := Γ) p.j₀ p.d p.a.columns p.R p.m p.Q p.key p.payload
  have obs := SpreadPrefixOrbit.retained backReader frontReader (packetProgram p.P frontReader)
    perm inv U p.Q (succ p.j₀) p.a.columns p.R p.d p.y p.inner _ h w lay
    (congrSucc outside.andE₁) (congrSucc inside.andE₁) inside.andE₂.andE₁ pos raw
  have H : Γ ⊢[PRAAx] le one (h+h+w) :=
    le_trans (le_trans hh (le_add_right _ _)) (le_add_right _ _)
  exact .andI hv (.andI hc (.andI hf (.andI level (.andI H obs))))

theorem orbit_of_original (perm inv U : PTm 2) (h w : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (a : Γ ⊢[PRAAx] p.originalTests perm inv U h w) : Γ ⊢[PRAAx] p.projector (h+h+w) :=
  p.orbit_of_moments _ _ _ _ srcF srcG large (p.prefix_of_original perm inv U h w a)

#print axioms prefix_of_original
#print axioms orbit_of_original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
