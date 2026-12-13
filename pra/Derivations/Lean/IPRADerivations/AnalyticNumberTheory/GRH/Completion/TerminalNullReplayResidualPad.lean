import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetTrace

/-! Give unused slots an arbitrary grade without changing the entries used by a determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (slotHeight slotOrdinal subst_slotHeight subst_slotOrdinal slot_indices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

def padBody : PTm 2 :=
  let b := fstT (var 1)
  let p := sndT (var 1)
  sel (eqb (monus (slotHeight b (var 0)) (slotOrdinal b (var 0))) zero)
    (fstT p) (entry (sndT p) (var 0))

def padded (Q b L C : PTm n) := sequence padBody (slotCount Q b) (pairT b (pairT L C))
ipra_subst padded

theorem padded_at (Q b L C i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b)) :
    Γ ⊢[PRAAx] entry (padded Q b L C) i ≐
      sel (eqb (monus (slotHeight b i) (slotOrdinal b i)) zero) L (entry C i) := by
  refine (sequence_decode padBody hi).eqTrans ?_
  ipra_eval [padBody,sel,subst_eqb,subst_entry,subst_slotHeight,subst_slotOrdinal]

theorem padded_live (Q b L C i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b))
    (hgood : Γ ⊢[PRAAx] lt (slotOrdinal b i) (slotHeight b i)) :
    Γ ⊢[PRAAx] entry (padded Q b L C) i ≐ entry C i :=
  (padded_at _ _ _ _ _ hi).eqTrans
    (sel_zero (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 hgood.wk))))

theorem padded_dead (Q b L C i : PTm n) (hi : Γ ⊢[PRAAx] lt i (slotCount Q b))
    (hbad : Γ ⊢[PRAAx] le (slotHeight b i) (slotOrdinal b i)) :
    Γ ⊢[PRAAx] entry (padded Q b L C) i ≐ L :=
  (padded_at _ _ _ _ _ hi).eqTrans (sel_one (eqb_of_eq hbad))

theorem padded_slot (Q b L C s h k u : PTm n)
    (hs : Γ ⊢[PRAAx] lt s Q) (hh : Γ ⊢[PRAAx] lt h b)
    (hk : Γ ⊢[PRAAx] lt k h) (hu : Γ ⊢[PRAAx] lt u b) :
    Γ ⊢[PRAAx] entry (padded Q b L C) (columnSlot b s h k u) ≐
      entry C (columnSlot b s h k u) := by
  have v := (slot_indices b s h k u hh hk hu).andE₂
  exact padded_live _ _ _ _ _ (column_slot_lt _ _ _ _ _ _ hs hh hk hu)
    (lt_congr v.andE₂.andE₁.eqSymm v.andE₁.eqSymm hk)

#print axioms padded_at
#print axioms padded_live
#print axioms padded_dead
#print axioms padded_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
