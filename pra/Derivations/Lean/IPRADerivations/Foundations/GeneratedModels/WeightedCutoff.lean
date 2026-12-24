import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.GeneratedModels.RowInduction
import IPRADerivations.Foundations.GeneratedModels.WeightedSelection
import IPRADerivations.Foundations.TruncatedProduct

/-! # A finite cutoff for products over selected rows

H(i,b) is a lower estimate for the mass retained from the first i
factors with budget b. The recurrence partitions the retained objects
according to whether they use the last factor. Repeated use is allowed.
A bound on the sum of charges then controls the entire product. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory mem_or_iff of_derivation)
open GeneratedModels.TermHull (row_induction)
open ModelCompleteness (PRAModel)

variable {D : PRAModel} {x : D.V} {n : ℕ} {Γ : List (Fm PTm n)}
variable (U F C : PTm 2) (H : PTm 3)

private def bound (S K T z y w i b : PTm n) : Fm PTm n :=
  let P := S * ap2 (prodF (factor U F)) i z
  let R := K*T * ap2 (prodF (base U)) i z
  le (P * (K*b)) (R * inst3 H i b w + P * ap2 (sumF C) i y)

def mark (F : PTm 2) (i z : PTm n) := eqb (inst2 F i z) zero

/-- H(i+1,b) contains the previous row and, on a selected row,
the mass at b−l divided by d+1. -/
def splitAt (z w i b l : PTm n) : Fm PTm n :=
  let e := mark F i z
  let v := inst2 (base U) i z + e
  le (v * inst3 H i b w + e * inst3 H (succ i) (monus b l) w) (v * inst3 H (succ i) b w)

private theorem factor_at (i z : PTm n) :
    Γ ⊢[PRAAx] inst2 (factor U F) i z ≐ inst2 (base U) i z + mark F i z := by
  simp only [factor,mark,inst2,PTm.subst_add,subst_eqb,ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

private theorem advance {S K T z y w i b l : PTm n}
    (old : Γ ⊢[PRAAx] bound U F C H S K T z y w i b)
    (back : Γ ⊢[PRAAx] bound U F C H S K T z y w (succ i) (monus b l))
    (split : Γ ⊢[PRAAx] splitAt U F H z w i b l)
    (cost : Γ ⊢[PRAAx] le (mark F i z * K * l) (inst2 (base U) i z * inst2 C i y)) :
    Γ ⊢[PRAAx] bound U F C H S K T z y w (succ i) b := by
  have hd : Γ ⊢[PRAAx] le one (inst2 (base U) i z) := by
    simp only [base,inst2,ConciseIPRA.PTm.subst_succ]
    exact Common.one_le_succ _
  dsimp only [bound] at back ⊢
  ipra_rw [prod_succ' (factor U F),factor_at,prod_succ' (base U),sum_succ',
    ← mul_assoc S,← mul_assoc (K*T)] at back
  ipra_rw [prod_succ' (factor U F),factor_at,prod_succ' (base U),sum_succ',
    ← mul_assoc S,← mul_assoc (K*T)]
  exact TruncatedProduct.advance hd old back split cost

private theorem decrease {b l : PTm n} (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] le one l) :
    Γ ⊢[PRAAx] lt (monus b l) b := by
  have pos := Common.pos_of_one_le hb
  refine lt_of_le_of_lt (Order.monus_le_of_le_add ?_) (Common.pred_lt pos)
  ipra_le! with [hl,pos]

private theorem empty {S K T z y w i b : PTm n} (hb : Γ ⊢[PRAAx] le b zero) :
    Γ ⊢[PRAAx] bound U F C H S K T z y w i b := by
  unfold bound
  ipra_le! with [hb]

/-- The total product is at most twice the mass at the cutoff,
after removing the scale S. The charges use the independent scale K. -/
theorem weight_cutoff {N S K T z y w : PTm 1} (length : PTm 1 → PTm 1)
    (pos : le one (K*T) ∈ theory D x)
    (budget : le (two * ap2 (sumF C) N y) (K*T) ∈ theory D x)
    (seed : ∀ b, le one b ∈ theory D x → le b T ∈ theory D x →
      le S (inst3 H zero b w) ∈ theory D x)
    (len : ∀ i, lt i N ∈ theory D x → le one (length i) ∈ theory D x)
    (cost : ∀ i, lt i N ∈ theory D x →
      le (mark F i z * K * length i) (inst2 (base U) i z * inst2 C i y) ∈ theory D x)
    (split : ∀ i, lt i N ∈ theory D x → ∀ b, le one b ∈ theory D x → le b T ∈ theory D x →
      splitAt U F H z w i b (length i) ∈ theory D x) :
    le (S * weight U F N z) (two * denominator U N z * inst3 H N T w) ∈ theory D x := by
  let sh := fun t : PTm 1 => Syn.shift (Syn.shift t)
  let φ := bound U F C H (sh S) (sh K) (sh T) (sh z) (sh y) (sh w) (Syn.shift (var 0)) (var 0)
  let P := fun i b => bound U F C H S K T z y w i b ∈ theory D x
  have read (i b : PTm 1) :
      (φ.subst (Syn.up (Syn.inst i))).subst (Syn.inst b) ∈ theory D x ↔ P i b := by
    simp only [φ,P,bound,sh,subst_le,PTm.subst_mul,PTm.subst_add,subst_ap2,subst_inst3,
      Syn.subst_var,Syn.up_zero,Syn.inst_zero,Syn.subst_up_shift,Syn.subst_inst_shift]
  have rows : ∀ b, lt b (succ T) ∈ theory D x → P N b := by
    refine row_induction N (succ T) φ trivial read ?_ ?_
    · intro b hb
      rcases mem_or_iff.mp (of_derivation (M := D) (x := x) .nil (lt_or_le zero b)) with h | h
      · have lim := ipra_fact [hb] => Common.le_of_lt_succ hb
        dsimp only [P,bound]
        ipra_derive [lim,start := seed b h lim]
        ipra_rw [prod_zero (factor U F),prod_zero (base U),sum_zero]
        ipra_le! with [lim,start]
      · exact ipra_fact [h] => empty U F C H h
    · intro i hi old b hb back
      rcases mem_or_iff.mp (of_derivation (M := D) (x := x) .nil (lt_or_le zero b)) with h | h
      · have lim := ipra_fact [hb] => Common.le_of_lt_succ hb
        have drop := ipra_fact [h,hl := len i hi] => decrease h hl
        exact ipra_fact [a := old b hb,r := back _ drop,s := split i hi b h lim,c := cost i hi] =>
          advance U F C H a r s c
      · exact ipra_fact [h] => empty U F C H h
  have finalRow := rows T (of_derivation .nil (Common.lt_succ_of_le (le_refl T)))
  exact ipra_fact [pos,budget,finalRow] => TruncatedProduct.finish pos budget finalRow

#print axioms weight_cutoff

end LeanProofs.IPRA.Foundations.WeightedSelection
