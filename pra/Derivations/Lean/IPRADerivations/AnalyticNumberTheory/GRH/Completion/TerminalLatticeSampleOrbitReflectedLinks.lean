import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionDiscard

/-! On a reflected regular sample a single reconstruction error at the identity controls every omitted component. This spends the combined two-level budget without an extra factor of two. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open NearRowsCofinal (cutoffCoordinate)
open SpreadProjectedOrbit (Links price discarded)
open SpreadPacketAction (Levels)
open SpreadPacketProjection (errorBound discarded_of_error)
open SpreadLinkYoung (deviation_test)
open SpreadTranslatedTable (translate)

variable {Γ : List (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def reconstruction (W : PTm 1) :=
  errorBound p.Q (translate p.ambientPacket p.R p.d zero p.inner) W p.a.columns p.R p.d
    SpreadLevelScale.discarded

variable (L : Levels 1) (D A W : PTm 1)

theorem reflected_discarded (f : Γ ⊢[PRAAx] L.valid)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K)
    (e : Γ ⊢[PRAAx] (p.reflectedSample L D A).reconstruction W) :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] discarded u.ambientPacket u.Q (succ u.j₀) u.a.columns u.R u.d u.inner
      SpreadLevelScale.discarded := by
  intro u
  have c := p.reflected_rows L D A hd h
  have a := (p.reflected L D A).residue_action L f (p.reflected_columns L D A f hd)
    (p.reflected_shape L D A) c
  exact discarded_of_error u.ambientPacket residueDiff residueRecover residueOperator u.Q (succ u.j₀)
    u.a.columns u.R u.d u.inner W _ c a (p.reflected_stable L D A f hd h) e

theorem reflected_links (s₀ : Links 1)
    (f : Γ ⊢[PRAAx] L.valid) (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K)
    (hc : Γ ⊢[PRAAx] le one p.c)
    (hf : Γ ⊢[PRAAx] le p.f (TerminalJoinNearBound.base s cutoffCoordinate t))
    (hl : Γ ⊢[PRAAx] le (pw (TerminalJoinNearBound.base s cutoffCoordinate t) (num 9)) (succ p.z)) :
    let u := p.reflectedSample L D A
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    (Γ ⊢[PRAAx] deviation_test u.ambientPacket u.R u.d u.inner b) →
    (Γ ⊢[PRAAx] u.reconstruction W) →
    (Γ ⊢[PRAAx] price s₀ u.ambientPacket residueDiff (succ u.j₀) u.R u.d u.inner b u.a.columns) →
    (Γ ⊢[PRAAx] u.linkTests s₀ residueDiff residueRecover residueOperator) := by
  intro u b dev e cap
  have v := p.reflected_columns L D A f hd
  have sq := p.reflected_shape L D A (Γ := Γ)
  have c := p.reflected_rows L D A hd h
  have a := (p.reflected L D A).residue_action L f v sq c
  have drop := p.reflected_discarded L D A W f hd h e
  exact .andI v (.andI hc (.andI hf (.andI hl (.andI sq (.andI c (.andI a
    (.andI dev (.andI drop cap))))))))

#print axioms reflected_discarded
#print axioms reflected_links

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
