import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetInstances

/-! Pointwise rational correlations suffice for the full price at the constructed link. This works in any maximal consistent family, including nonstandard widths and group orders. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open GaussianPositiveRealArithmetic (positive)
open SpreadPacketAction (Levels)
open SpreadPacketBudget (links off off_mem excess)
open SpreadLinkYoung (deviation_test)
open SpreadProjectedOrbit (price)
open TerminalContext (Consistent Uses close)

variable {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

def correlations (F : PTm 2) (x T b : PTm 1) (Ω : Set (Fm PTm 1)) :=
  le one T ∈ Ω ∧ le (ap2 (sumF F) (succ p.j₀) x) (T*succ p.j₀) ∈ Ω ∧
  ∀ g : PTm 1, lt g (succ p.j₀) ∈ Ω → neg (zero ≐ g) ∈ Ω →
    positive (excess p.ambientPacket F p.R p.d p.inner x T b p.a.columns g) ∈ Ω

theorem reflected_price_mem (L : Levels 1) (D A b : PTm 1) (F : PTm 2) (x T : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω) (hc : le one p.c ∈ Ω)
    (hb : le (num 9) b ∈ Ω) (room : le (two*pw b (num 4)*D*L.count) p.d ∈ Ω) :
    let u := p.reflectedSample L D A
    deviation_test u.ambientPacket u.R u.d u.inner b ∈ Ω →
    u.correlations F x T b Ω →
    price (links u.ambientPacket b) u.ambientPacket residueDiff
      (succ u.j₀) u.R u.d u.inner b u.a.columns ∈ Ω := by
  intro u dev tests
  obtain ⟨ht,mass,h⟩ := tests
  have atG := off_mem u.ambientPacket F (succ u.j₀) u.R u.d u.inner x T b u.a.columns max h
  let Δ := [L.valid,le one p.c,le (num 9) b,le one T,le (two*pw b (num 4)*D*L.count) p.d,
    le (ap2 (sumF F) (succ u.j₀) x) (T*succ u.j₀),deviation_test u.ambientPacket u.R u.d u.inner b,
    off u.ambientPacket F (succ u.j₀) u.R u.d u.inner x T b u.a.columns]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,f,hc,hb,ht,room,mass,dev,atG])
    (p.reflected_price L D A b F x T (get 0) (get 1) (get 2) (get 3)
      (get 4) (get 5) (get 6) (get 7))

#print axioms reflected_price_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
