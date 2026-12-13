import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedMoment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionTailTest

/-! Use the actual retained coordinates of the identity packet. Only the omitted slots after reflection enter the resulting test. The retained rows require no estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianRationalRightMapRank (rightMap)
open SpreadPacketAction (Levels)
open SpreadPacketProjection (range_projection reflection tailTest error_of_tail)
open SpreadTranslatedTable (translate)

variable {Γ : List (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def initialPacket := translate p.ambientPacket p.R p.d zero p.inner
def initialCoordinates := rightMap p.Q p.initialPacket p.a.columns p.R p.d

def rotated (A : PTm 1) :=
  let P := SpreadPacketProjection.range residueRows A (succ p.j₀) p.K p.a.classes p.inner
  rightMap (reflection P p.R) p.initialPacket p.R p.R p.d

def tailBudget (D A : PTm 1) :=
  tailTest (p.rotated A) D p.K p.a.classes p.d SpreadLevelScale.discarded

theorem reconstruct_tail (L : Levels 1) (D A : PTm 1)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K)
    (e : Γ ⊢[PRAAx] (p.reflectedSample L D A).tailBudget D A) :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] u.reconstruction u.initialCoordinates := by
  intro u
  exact error_of_tail _ u.initialPacket D u.K u.a.classes u.d _ hd h
    (range_projection residueRows A (succ u.j₀) u.K u.a.classes u.inner) e

open TerminalContext (Consistent Uses close)

theorem reconstruct_tail_mem (L : Levels 1) (D A : PTm 1)
    {Ω : Set (Fm PTm 1)} (max : Maximal Consistent Ω)
    (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω)
    (e : (p.reflectedSample L D A).tailBudget D A ∈ Ω) :
    let u := p.reflectedSample L D A
    u.reconstruction u.initialCoordinates ∈ Ω := by
  let Δ := [le one D,le D p.K,(p.reflectedSample L D A).tailBudget D A]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,hd,h,e])
    (p.reconstruct_tail L D A (get 0) (get 1) (get 2))

#print axioms reconstruct_tail
#print axioms reconstruct_tail_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
