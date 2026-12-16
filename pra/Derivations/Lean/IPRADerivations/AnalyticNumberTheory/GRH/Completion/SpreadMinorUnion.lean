import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDeterminant
import IPRADerivations.Combinatorics.WeightedTests.SpreadMinorBudget

/-! Union bound for the complement of the open locus. If every
leading minor passes its test at a chosen place, the element is
open. Consequently only the failing minors can contribute. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion

open_ipra
open SpreadResidueCount (count total successes subst_count subst_total)
open SpreadResidueSingular (kernel kernel_at rank_drop row lower)
open SpreadMinorBudget (admissible field union_cost)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def passes (bad : PTm 2) (m s z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    inst2 bad (Syn.shift s) (pairT (var 0) (Syn.shift z)) ≐ zero)

def covers (bad closed : PTm 2) (G m z : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift G) ⟶
    le (inst2 closed (var 0) (Syn.shift z)) one ⋏
    (passes bad (Syn.shift m) (var 0) (Syn.shift z) ⟶ inst2 closed (var 0) (Syn.shift z) ≐ zero))

def paid (w bad : PTm 2) (G m b y z T : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    le (pw (Syn.shift b) (num 10)*total w bad (Syn.shift G) (Syn.shift y) (pairT (var 0) (Syn.shift z)))
      (num 3*Syn.shift T))

ipra_subst passes [Syn.subst_shift,Syn.shift_subst]
ipra_subst covers [Syn.subst_shift,Syn.shift_subst]
ipra_subst paid [Syn.subst_shift,Syn.shift_subst]

private theorem passed (bad : PTm 2) (m s z : PTm n)
    (h : Γ ⊢[PRAAx] le (count (kernel bad) m s z) zero) :
    Γ ⊢[PRAAx] passes bad m s z := by
  unfold count at h
  unfold passes
  ipra_enter [hi] with [h]
  have u := le_antisymm (le_trans (term_le_sum _ hi) h) (zero_le _)
  rw [inst2_colB,kernel_at] at u
  ipra_rw [fst_pair _ _,snd_pair _ _] at u
  exact u

private theorem included (bad : PTm 2) (m s z c : PTm n)
    (h : Γ ⊢[PRAAx] le c one ⋏ (passes bad m s z ⟶ c ≐ zero)) :
    Γ ⊢[PRAAx] le (one*c) (count (kernel bad) m s z) := by
  ipra_rw [one_mul _] using [subst_count]
  refine .orE (lt_or_le zero (count (kernel bad) m s z)) (le_trans h.andE₁.wk .hyp0) ?_
  exact le_congr (h.andE₂.wk.impE (passed _ _ _ _ .hyp0)).eqSymm (.eqRefl _) (zero_le _)

theorem cover (bad closed : PTm 2) (G m z : PTm n)
    (h : Γ ⊢[PRAAx] covers bad closed G m z) :
    Γ ⊢[PRAAx] rank_drop bad closed G m one z := by
  unfold rank_drop
  ipra_enter [hs] using [subst_count]
  exact included bad _ _ _ _ (h.allOpen.wk.impE hs)

theorem sum_paid (w bad : PTm 2) (G m b y z T : PTm n)
    (h : Γ ⊢[PRAAx] paid w bad G m b y z T) :
    Γ ⊢[PRAAx] le (pw b (num 10)*successes w (kernel bad) G m y z) (m*(num 3*T)) := by
  unfold successes
  ipra_sum_lin on m [hi]
  ipra_rw [row w bad _ _ _ _] using [subst_total]
  exact h.allOpen.wk.impE hi

theorem union (w bad closed : PTm 2) (G m b q k r y z T : PTm n)
    (a : Γ ⊢[PRAAx] admissible b q k m r)
    (c : Γ ⊢[PRAAx] covers bad closed G m z)
    (h : Γ ⊢[PRAAx] paid w bad G m b y z T) :
    Γ ⊢[PRAAx] le (pw b (num 4)*total w closed G y z) T := by
  have hb := (field _ _ _ _ _ a).andE₁
  have lo := lower w bad closed G m one y z (cover _ _ _ _ _ c)
  have hi := sum_paid w bad _ _ _ _ _ _ h
  have cap := mul_le_mul_right T (union_cost _ _ _ _ _ a)
  have e := le_trans (mul_le_mul_left (pw b (num 10)) lo) (le_trans hi
    (le_congr (mul_assoc _ _ _) (.eqRefl _) cap))
  apply Common.mul_cancel_le (pw_one_le hb (num 6))
  refine le_congr ?_ (.eqRefl _) e
  ipra_rw [show Γ ⊢[PRAAx] (num 10 : PTm n) ≐ num 6+num 4 by ipra_ring] using [subst_total]
  exact (congrMul (pw_add b (num 6) (num 4)) (one_mul _)).eqTrans (mul_assoc _ _ _)

#print axioms union

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMinorUnion
