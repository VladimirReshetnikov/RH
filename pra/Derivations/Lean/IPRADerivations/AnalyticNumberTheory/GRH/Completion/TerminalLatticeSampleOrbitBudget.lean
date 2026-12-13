import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitReflectedLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetCorrelation

/-! The reflected packet has one equal copy of the retained dimension per group element. Cancel the full group order from the identity charge before estimating the correlations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels)
open SpreadGreedyStack (fields)
open SpreadPacketBudget (off links of_correlations)
open SpreadProjectedOrbit (price)
open SpreadLinkYoung (deviation_test)

variable {Γ : List (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem level_room (D N b : PTm 1) (hf : Γ ⊢[PRAAx] le one p.f)
    (hl : Γ ⊢[PRAAx] le (pw b (num 9)) (succ p.z))
    (a : Γ ⊢[PRAAx] le (two*D*N) (p.c*pw (succ p.z) (pred p.f)*pw b (num 5))) :
    Γ ⊢[PRAAx] le (two*pw b (num 4)*D*N) p.d := by
  have e : Γ ⊢[PRAAx] pw b (num 5)*pw b (num 4) ≐ pw b (num 9) :=
    (pw_add _ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) (by ipra_ring))
  have h := le_trans (mul_le_mul_right (pw b (num 4)) a)
    (le_congr ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) e)).eqSymm (.eqRefl _)
      (mul_le_mul_left (p.c*pw (succ p.z) (pred p.f)) hl))
  exact le_congr (by ipra_ring) ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _)
    ((pw_succ _ _).eqSymm.eqTrans (congrPw (.eqRefl _) (Common.pos_of_one_le hf).eqSymm)))) h

theorem reflected_room (L : Levels 1) (D A b : PTm 1) (f : Γ ⊢[PRAAx] L.valid)
    (a : Γ ⊢[PRAAx] le (two*pw b (num 4)*D*L.count) p.d) :
    let u := p.reflectedSample L D A
    Γ ⊢[PRAAx] le (two*pw b (num 4)*u.a.columns) (succ u.j₀*u.d) := by
  intro u
  change Γ ⊢[PRAAx] le (two*pw b (num 4)*(D*(L.count*L.order))) (succ (pred L.order)*p.d)
  exact le_congr (by ipra_ring) (congrMul (Common.pos_of_one_le (L.positive f)) (.eqRefl _))
    (mul_le_mul_left L.order a)

theorem reflected_price (L : Levels 1) (D A b : PTm 1) (F : PTm 2) (x T : PTm 1)
    (f : Γ ⊢[PRAAx] L.valid) (hc : Γ ⊢[PRAAx] le one p.c)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (ht : Γ ⊢[PRAAx] le one T)
    (room : Γ ⊢[PRAAx] le (two*pw b (num 4)*D*L.count) p.d) :
    let u := p.reflectedSample L D A
    (Γ ⊢[PRAAx] le (ap2 (sumF F) (succ u.j₀) x) (T*succ u.j₀)) →
    (Γ ⊢[PRAAx] deviation_test u.ambientPacket u.R u.d u.inner b) →
    (Γ ⊢[PRAAx] off u.ambientPacket F (succ u.j₀) u.R u.d u.inner x T b u.a.columns) →
    (Γ ⊢[PRAAx] price (links u.ambientPacket b) u.ambientPacket residueDiff
      (succ u.j₀) u.R u.d u.inner b u.a.columns) := by
  intro u mass dev bounds
  have a := fields (Γ := Γ) u.j₀ u.d u.R u.m (pairT u.key u.payload)
  have hd := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ p.z) p.f)
  exact of_correlations _ _ _ _ _ _ _ _ _ _ _ (congrSucc a.andE₁) a.andE₂.andE₂.andE₁ a.andE₂.andE₁
    hd hb ht (p.reflected_room L D A b f room) mass dev bounds

#print axioms level_room
#print axioms reflected_room
#print axioms reflected_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
