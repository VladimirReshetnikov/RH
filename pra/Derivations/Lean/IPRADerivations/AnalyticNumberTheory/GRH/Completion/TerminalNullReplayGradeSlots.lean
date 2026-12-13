import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetDirection

/-! Decode every padded slot by Euclidean division. For active ordinals
this also recovers the predecessor height used by the grade table. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open MinorSubst (slotHeight slotOrdinal slotSite)

theorem decode_slot (Q b i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) :
    Γ ⊢[PRAAx] lt (slotHeight b i) b ⋏
      columnSlot b (slotSite b i) (slotHeight b i) (slotOrdinal b i) (MinorSubst.slotRow b i) ≐ i := by
  unfold slotCount at hi
  have pos := Common.pos_of_one_le (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hi))
  have restore (x : PTm n) : Γ ⊢[PRAAx] quo x b*b + rem x b ≐ x :=
    (congrAdd (mul_comm _ _) (.eqRefl _)).eqTrans (div_mod_at pos).andE₁.eqSymm
  refine .andI (div_mod_at (x := quo (quo i b) b) pos).andE₂ ?_
  unfold columnSlot slotSite slotHeight slotOrdinal MinorSubst.slotRow
  ipra_rw [restore,restore,restore]

theorem active_slot (Q b i s r : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b))
    (hgood : Γ ⊢[PRAAx] lt (slotOrdinal b i) (slotHeight b i))
    (hs : Γ ⊢[PRAAx] slotSite b i ≐ s) (hr : Γ ⊢[PRAAx] MinorSubst.slotRow b i ≐ r) :
    let h := pred (slotHeight b i)
    Γ ⊢[PRAAx] lt (succ h) b ⋏ lt (slotOrdinal b i) (succ h) ⋏
      i ≐ GradeBudget.index b s h (slotOrdinal b i) r := by
  intro h
  have read := decode_slot Q b i hi
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hgood)
  refine .andI (lt_congr pos (.eqRefl _) read.andE₁) (.andI (lt_congr (.eqRefl _) pos hgood) ?_)
  refine read.andE₂.eqSymm.eqTrans ?_
  unfold GradeBudget.index
  ipra_rw [hs,hr,pos] using [subst_columnSlot]

#print axioms decode_slot
#print axioms active_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
