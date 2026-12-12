import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadFixerReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTranslatedPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedBudget

/-! The b⁻⁴ slack in the fixer estimate fits inside the extra unit
of the rational second moment budget at the two-level scale. -/

set_option autoImplicit false
set_option maxHeartbeats 410000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkPayment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (comparison_of_cleared)
open RationalIntegerNormalization (normalize_preserves_value)
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (recorded)
open SpreadTranslatedMoment (limit budget fourth subst_fourth cleared)
open SpreadLeadingMinor (moment)
open SpreadRamifiedBudget (accuracy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def main (G d A H R : PTm n) := G*d*d*(A*H)*(A*H)*fourth R

ipra_subst main

theorem fit (b : PTm n) (hb : Γ ⊢[PRAAx] le (num 9) b) :
    Γ ⊢[PRAAx] le (num 9*accuracy b) (pw b (num 4)) := by
  have e : Γ ⊢[PRAAx] pw b (num 4) ≐ b*b*(b*b) :=
    (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] num 4 ≐ two+two) (.eqRefl b)).eqTrans
      ((pw_add _ _ _).eqTrans (congrMul (Common.pw_two b) (Common.pw_two b)))
  unfold accuracy
  refine le_congr (.eqRefl _) e.eqSymm ?_
  ipra_le 𝔞 b*𝔞 b*((𝔞 b+9)*sl hb+9)

theorem absorb (G d A H R b W : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le (num 9*A) (pw b (num 4)))
    (h : Γ ⊢[PRAAx] le (pw b (num 4)*W) ((pw b (num 4)+num 9)*main G d A H R)) :
    Γ ⊢[PRAAx] le W (limit G d A H*fourth R) := by
  unfold main at h
  unfold limit
  apply Common.mul_cancel_le (pw_one_le hb (num 4))
  ipra_le sl h + 𝔞 G*𝔞 d*𝔞 d*𝔞 A*𝔞 H*𝔞 H*𝔞 (fourth R)*sl ha

theorem payment (C : Coordinates) (S : PTm 3) (G M d y R L b : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hd : Γ ⊢[PRAAx] le one d) (hl : Γ ⊢[PRAAx] le one L)
    (r : Γ ⊢[PRAAx] recorded C S G M d y R)
    (e : Γ ⊢[PRAAx] le (pw b (num 4)*(L*moment C G d y))
      ((pw b (num 4)+num 9)*main G d (accuracy b) (accuracy b) R)) :
    Γ ⊢[PRAAx] budget S G M d y (accuracy b) (accuracy b) L := by
  unfold recorded at r
  ipra_rcases r as ⟨hg,hm,hw,hr,panel⟩
  have h₂ := Common.one_le_mul _ _ hr hr
  exact comparison_of_cleared _ _ _ _ (fourth R) L (Common.one_le_mul _ _ h₂ h₂) hl
    (cleared C S G M d y R hg hm hw hr panel hd)
    (normalize_preserves_value _ _ hl)
    (absorb G d _ _ R b _ (by ipra_le! with [hb]) (fit _ hb) e)

#print axioms payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkPayment
