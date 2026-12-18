import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProduct

/-! # Bilinearity of the product of rectangular residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
  (rem_mul_congr rem_eq_of_eq_rem rem_sum_add rem_add_rems)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m k i j : PTm n}

theorem dot_add_left (l A B C j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] rem (dot p m l (add p m l A B) C i j) p ≐
      rem (dot p m l A C i j + dot p m l B C i j) p := by
  unfold dot
  refine rem_sum_add _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [ha] with [hp,hi] using [subst_args,subst_add]
  ipra_rw [factor_at,factor_at,factor_at] using [subst_entry]
  have pos := Common.pos_of_one_le hp
  exact (rem_mul_congr pos (rem_eq_of_eq_rem pos (add_at _ _ hp hi ha)) (.eqRefl _)).eqTrans
    (congrAp2 remF (add_mul _ _ _) (.eqRefl _))

theorem dot_add_right (m l A B C i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rem (dot p m l A (add p l k B C) i j) p ≐
      rem (dot p m l A B i j + dot p m l A C i j) p := by
  unfold dot
  refine rem_sum_add _ _ _ _ _ _ _ _ hp ?_
  ipra_enter [ha] with [hp,hj] using [subst_args,subst_add]
  ipra_rw [factor_at,factor_at,factor_at] using [subst_entry]
  have pos := Common.pos_of_one_le hp
  exact (rem_mul_congr pos (.eqRefl _) (rem_eq_of_eq_rem pos (add_at _ _ hp ha hj))).eqTrans
    (congrAp2 remF (mul_add _ _ _) (.eqRefl _))

theorem add_mul (m l k A B C : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k (add p m l A B) C ≐
      add p m k (mul p m l k A C) (mul p m l k B C) := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_mul,subst_add]
  refine (mul_at _ _ _ hp hi hj).eqTrans ((dot_add_left _ _ _ _ _ hp hi).eqTrans ?_)
  exact (rem_add_rems _ _ (Common.pos_of_one_le hp)).eqTrans
    ((add_at _ _ hp hi hj).eqTrans (congrAp2 remF
      (congrAdd (mul_at _ _ _ hp hi hj) (mul_at _ _ _ hp hi hj)) (.eqRefl _))).eqSymm

theorem mul_add (m l k A B C : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] mul p m l k A (add p l k B C) ≐
      add p m k (mul p m l k A B) (mul p m l k A C) := by
  refine ext hp (mul_lt _ _ _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_mul,subst_add]
  refine (mul_at _ _ _ hp hi hj).eqTrans ((dot_add_right _ _ _ _ _ _ hp hj).eqTrans ?_)
  exact (rem_add_rems _ _ (Common.pos_of_one_le hp)).eqTrans
    ((add_at _ _ hp hi hj).eqTrans (congrAp2 remF
      (congrAdd (mul_at _ _ _ hp hi hj) (mul_at _ _ _ hp hi hj)) (.eqRefl _))).eqSymm

#print axioms add_mul
#print axioms mul_add

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
