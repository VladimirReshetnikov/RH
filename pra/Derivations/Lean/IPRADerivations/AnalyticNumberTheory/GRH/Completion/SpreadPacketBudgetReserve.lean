import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkPayment

/-! Absorb the unit-scale error with the original fourth-power reserve whenever the source is at least as wide as the retained space. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadRamifiedBudget (accuracy)
open SpreadLinkPayment (main)
open SpreadTranslatedMoment (fourth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cap_paid (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (pw b (num 4)*cap b)
      ((pw b (num 4)+one)*(accuracy b*accuracy b)*(accuracy b*accuracy b)) := by
  have e : Γ ⊢[PRAAx] pw b (num 4) ≐ b*b*(b*b) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 4 ≐ two+two) (.eqRefl b)).eqTrans
      ((pw_add _ _ _).eqTrans (congrMul (Common.pw_two b) (Common.pw_two b)))
  have h := le_congr (.eqRefl _) e (pw_one_le hb (num 4))
  ipra_rw [e]
  unfold cap accuracy
  ipra_le 𝔞 b*𝔞 b*𝔞 b*𝔞 b*(sl h+3967*𝔞 b*𝔞 b*𝔞 b*𝔞 b)

def room (v d b : PTm n) :=
  le (pw b (num 4)*cap b*v) ((pw b (num 4)+one)*(accuracy b*accuracy b)*(accuracy b*accuracy b)*d)

theorem balanced (v d b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le v d) :
    Γ ⊢[PRAAx] room v d b :=
  Common.mul_le_mul (cap_paid b hb) h

theorem absorb_peak (G d b v R Z : PTm n)
    (w : Γ ⊢[PRAAx] room v d b)
    (e : Γ ⊢[PRAAx] le Z (G*(cap b*d*fourth R))) :
    Γ ⊢[PRAAx] le (pw b (num 4)*(v*Z))
      ((pw b (num 4)+one)*main G d (accuracy b) (accuracy b) R) := by
  unfold room at w
  unfold main
  ipra_le 𝔞 (pw b (num 4))*𝔞 v*sl e + 𝔞 G*𝔞 d*𝔞 (fourth R)*sl w

#print axioms cap_paid
#print axioms balanced
#print axioms absorb_peak

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
