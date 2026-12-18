import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriple

/-! # Associativity for packed rectangular products by finite Fubini -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_sum_congr rem_mul_congr rem_eq_of_eq_rem)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i j : PTm n}

theorem dot_mul_left (l r A B C j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rem (dot p m r (mul p m l r A B) C i j) p ≐
      rem (ap2 (sumF (pB triple)) r (pairT l (tripleData p m l r A B C i j))) p := by
  unfold dot
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hp) ?_
  ipra_enter [hb] with [hp,hi] using [subst_tripleData,subst_args,subst_mul]
  ipra_rw [factor_at,triple_col] using [subst_entry,subst_dot]
  have pos := Common.pos_of_one_le hp
  exact rem_mul_congr pos (rem_eq_of_eq_rem pos (mul_at _ _ _ hp hi hb)) (.eqRefl _)

theorem dot_mul_right (m l r A B C i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rem (dot p m l A (mul p l r k B C) i j) p ≐
      rem (ap2 (sumF (oB triple)) l (pairT r (tripleData p m l r A B C i j))) p := by
  unfold dot
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_one_le hp) ?_
  ipra_enter [ha] with [hp,hj] using [subst_tripleData,subst_args,subst_mul]
  ipra_rw [factor_at,triple_row] using [subst_entry,subst_dot]
  have pos := Common.pos_of_one_le hp
  exact rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (mul_at _ _ _ hp ha hj))

theorem mul_assoc (m l r k A B C : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m r k (mul p m l r A B) C ≐ mul p m l k A (mul p l r k B C) := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_mul]
  refine (mul_at _ _ _ hp hi hj).eqTrans ((dot_mul_left _ _ _ _ _ _ hp hi).eqTrans ?_)
  exact (congrAp2 remF (fubini _ _ _ _).eqSymm (.eqRefl _)).eqTrans
    ((mul_at _ _ _ hp hi hj).eqTrans (dot_mul_right _ _ _ _ _ _ _ hp hj)).eqSymm

#print axioms mul_assoc

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
