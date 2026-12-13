import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceStack

/-! Check the slot bounds at a fixed column and label index. Keeping
both free permits quantifier-free induction over the prefixes of the network. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def safe (Q N S V j i : PTm n) :=
  let v := entry V j
  lt (entry S j) Q ⋏ lt (sndT v) N ⋏ (lt i (sndT v) ⟶ lt (entry (fstT v) i) N)
ipra_subst safe

theorem safe_at (Q N S V r j i : PTm n) (h : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (hj : Γ ⊢[PRAAx] lt j r) : Γ ⊢[PRAAx] safe Q N S V j i := by
  have a : Γ ⊢[PRAAx] slotRecord Q N (entry S j) (entry V j) := by
    ipra_elim h at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]
  refine .andI a.andE₁ (.andI a.andE₂.andE₁ (.impI ?_))
  ipra_elim a.andE₂.andE₂.wk at i with [Prf.hyp0] using [TerminalFillingKronecker.labelRange,
    subst_entry]

theorem safe_join (Q N S V r U W s j i : PTm n) (a : Γ ⊢[PRAAx] lt j r ⟶ safe Q N S V j i)
    (b : Γ ⊢[PRAAx] slotLayout Q N U W s) (hj : Γ ⊢[PRAAx] lt j (r+s)) :
    Γ ⊢[PRAAx] safe Q N (join S r U s) (join V r W s) j i := by
  ipra_cases (lt_or_le j r) as [early,late] with [a,b,hj]
  · simp only [safe]
    ipra_rw [join_left S r U s j early,join_left V r W s j early] using [subst_entry]
    exact a.impE early
  · have small : le r j :: Γ ⊢[PRAAx] lt (monus j r) s := by ipra_le! with [hj,eq_add_of_le late]
    have pos : le r j :: Γ ⊢[PRAAx] j ≐ r + monus j r :=
      eq_add_of_le late
    simp only [safe]
    ipra_rw [pos,join_right S r U s _ small,join_right V r W s _ small] using [subst_entry]
    exact safe_at _ _ _ _ _ _ _ b small

#print axioms safe_at
#print axioms safe_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
