import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetDomination

/-! At balanced width the action bounds the entire link panel by the one original Gram estimate. No tests on the translated packets are used. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels)
open SpreadGreedyStack (fields)
open SpreadPacketBudget (links of_domination room unitTest)
open SpreadProjectedOrbit (price)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)}
variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem dominated_price (L : Levels 1) (D A b : PTm 1)
    (f : Γ ⊢[PRAAx] L.valid) (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D p.K)
    (hc : Γ ⊢[PRAAx] le one p.c) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (w : Γ ⊢[PRAAx] room (D*L.classes) p.d b) :
    let u := p.reflectedSample L D A
    (Γ ⊢[PRAAx] unitTest u.ambientPacket u.R u.d u.inner b) →
    (Γ ⊢[PRAAx] price (links u.ambientPacket b) u.ambientPacket residueDiff
      (succ u.j₀) u.R u.d u.inner b u.a.columns) := by
  intro u e
  have a := fields (Γ := Γ) u.j₀ u.d u.R u.m (pairT u.key u.payload)
  have v := p.reflected_columns L D A f hd
  have act := (p.reflected L D A).residue_action L f v (p.reflected_shape L D A)
    (p.reflected_rows L D A hd h)
  have hm : Γ ⊢[PRAAx] le one u.R := le_trans v (mul_le_mul_right L.classes h)
  have hw := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ p.z) p.f)
  exact of_domination _ _ _ _ _ _ _ _ _ _ (congrSucc a.andE₁) a.andE₂.andE₂.andE₁ a.andE₂.andE₁
    act hm hw hb w e

theorem dominated_price_mem (L : Levels 1) (D A b : PTm 1) (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω) (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) (hc : le one p.c ∈ Ω)
    (hb : le (num 9) b ∈ Ω) (w : room (D*L.classes) p.d b ∈ Ω) :
    let u := p.reflectedSample L D A
    unitTest u.ambientPacket u.R u.d u.inner b ∈ Ω →
    price (links u.ambientPacket b) u.ambientPacket residueDiff
      (succ u.j₀) u.R u.d u.inner b u.a.columns ∈ Ω := by
  intro u e
  let Δ := [L.valid,le one D,le D p.K,le one p.c,le (num 9) b,room (D*L.classes) p.d b,
    unitTest u.ambientPacket u.R u.d u.inner b]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,f,hd,h,hc,hb,w,e])
    (p.dominated_price L D A b (get 0) (get 1) (get 2) (get 3) (get 4) (get 5) (get 6))

#print axioms dominated_price
#print axioms dominated_price_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
