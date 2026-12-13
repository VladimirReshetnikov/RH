import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPrice

/-! The b⁻⁴ reserve pays for the identity when 2 b⁴ times the retained dimension fits inside the number of source columns across all translates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadTranslatedMoment (fourth)
open SpreadLinkPayment (main)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unitCost (d b : PTm n) := d*d*(accuracy b*accuracy b)*(accuracy b*accuracy b)
ipra_subst unitCost [accuracy]

theorem absorb (P v T F G d Y Z W : PTm n)
    (ht : Γ ⊢[PRAAx] le one T) (room : Γ ⊢[PRAAx] le (two*P*v) (G*d))
    (mass : Γ ⊢[PRAAx] le F (T*G))
    (base : Γ ⊢[PRAAx] le W (two*d*Y))
    (cost : Γ ⊢[PRAAx] le ((T*v)*Z) (F*(d*d*Y)+(T*v)*W)) :
    Γ ⊢[PRAAx] le (P*(v*Z)) ((P+one)*(G*d*d*Y)) := by
  apply Common.mul_cancel_le ht
  ipra_le 𝔞 P*sl cost + 𝔞 P*𝔞 d*𝔞 d*𝔞 Y*sl mass +
    𝔞 P*𝔞 T*𝔞 v*sl base + 𝔞 T*𝔞 d*𝔞 Y*sl room

theorem slack (b v T F G d R Z W : PTm n)
    (ht : Γ ⊢[PRAAx] le one T) (room : Γ ⊢[PRAAx] le (two*pw b (num 4)*v) (G*d))
    (mass : Γ ⊢[PRAAx] le F (T*G))
    (base : Γ ⊢[PRAAx] le W (two*accuracy b*accuracy b*accuracy b*accuracy b*d*fourth R))
    (cost : Γ ⊢[PRAAx] le ((T*v)*Z) (F*(unitCost d b*fourth R)+(T*v)*W)) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(v*Z)) ((pw b (num 4)+one)*
      main G d (accuracy b) (accuracy b) R) := by
  let Y := accuracy b*accuracy b*accuracy b*accuracy b*fourth R
  refine le_congr (.eqRefl _) ?_ (absorb _ _ _ _ _ _ Y _ _ ht room mass
    (le_congr (.eqRefl _) ?_ base) (le_congr (.eqRefl _) ?_ cost))
  · unfold main Y; ipra_ring
  · unfold Y; ipra_ring
  · unfold unitCost Y; ipra_ring

#print axioms absorb
#print axioms slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
