import IPRADerivations.Core.SumReflect
import IPRADerivations.Foundations.SignedTupleSum

/-! # Reversing a signed finite sum

Read the interval length and the original parameter from a pair.
Reversing each component preserves the signed sum, including at
length zero. This also transports a linear identity in which one
body is read in reverse order. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.ZB

open_ipra
open LeanProofs.IPRA.Foundations.SignedSumDifference (difference value total sum_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reversed (h : ZB) : ZB := ⟨rflBody h.pos, rflBody h.neg⟩

theorem reversed_at (h : ZB) (M z j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (h.reversed.val j (pairT M z)) (h.val (monus M (succ j)) z) := by
  have part (b : PTm 2) : Γ ⊢[PRAAx]
      inst2 (rflBody b) j (pairT M z) ≐ inst2 b (monus M (succ j)) z := by
    rw [inst2_rflBody]
    exact congrInst2 b (congrMonus (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)
  exact ZT.eq_of_parts (part h.pos) (part h.neg)

theorem sum_reversed (h : ZB) (M z : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (h.reversed.sum M (pairT M z)) (h.sum M z) :=
  ZT.eq_of_parts (sum_reflect h.pos M z).eqSymm (sum_reflect h.neg M z).eqSymm

theorem sum_reverse_linear (f g h r : ZB) (M x y z w : PTm n) (A B : ZT n)
    (row : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      ZT.eq (f.val (var 0) (Syn.shift x))
        (g.val (var 0) (Syn.shift y) -
          (A.subst fun i => var i.succ) * h.val (monus (Syn.shift M) (succ (var 0))) (Syn.shift z) +
          (B.subst fun i => var i.succ) * r.val (var 0) (Syn.shift w)))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum M x) (g.sum M y - A * h.sum M z + B * r.sum M w) := by
  have shift : Syn.shift (args A (pairT M z)) =
      args (A.subst fun i => var i.succ) (pairT (Syn.shift M) (Syn.shift z)) := by
    simp only [args,shift_pairT]
    rfl
  have step := sum_step (Γ := Γ) f (difference g h.reversed.weighted) r M x
    (pairT y (args A (pairT M z))) w B (by
      refine .allImpI ?_
      rw [shift_pairT,shift]
      apply ZT.derive
      rw [ZT.toZ_add,value,ZT.toZ_eq (weighted_at _ _ _ _),ZT.toZ_mul,
        ZT.toZ_eq (reversed_at _ _ _ _),← ZT.toZ_mul,← ZT.toZ_sub,← ZT.toZ_add]
      exact ZT.toZ_eq row.allImpOpen)
  apply ZT.derive
  rw [step,total,weighted_sum,ZT.toZ_eq (sum_reversed _ _ _)]
  simp only [ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul]

#print axioms reversed_at
#print axioms sum_reversed
#print axioms sum_reverse_linear

end LeanProofs.IPRA.ZB
