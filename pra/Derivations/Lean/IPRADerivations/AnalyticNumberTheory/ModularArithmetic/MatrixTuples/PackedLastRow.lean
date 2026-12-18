import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedConjugation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergKrylov

/-! # Conjugations preserving changes of the last row

Left multiplication can only mix the last row into earlier ones via
the last column. A unitriangular matrix and its inverse both fix that
coordinate column. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d K L A B i j : PTm n}

def sameHead (p d A B : PTm n) :=
  Fm.all (lt (succ (var 0)) (Syn.shift d) ⟶
    row (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift A) (var 0) ≐
    row (Syn.shift p) (Syn.shift d) (Syn.shift d) (Syn.shift B) (var 0))

ipra_subst sameHead [Syn.shift_subst,Syn.subst_shift,subst_row]

theorem sameHead_at (h : Γ ⊢[PRAAx] sameHead p d A B) (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d A i ≐ row p d d B i := by
  ipra_elim h at i with [hi] using [sameHead,subst_row]

theorem unitLower_last (h : Γ ⊢[PRAAx] unitLower p d K) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lowerColumn p d K (pred d) := by
  ipra_elim h at (pred d) with [Common.pred_lt (Common.pos_of_one_le hd)] using [unitLower,subst_lowerColumn]

theorem lower_inverse_last (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] unitLower p d K) (a : Γ ⊢[PRAAx] mul p d d d L K ≐ unit p d) :
    Γ ⊢[PRAAx] lowerColumn p d L (pred d) := by
  have r := Common.pos_of_one_le hd
  have b := Common.pred_lt r
  unfold lowerColumn
  ipra_enter [hi] with [hp,h,a,b,r] using [subst_entry,subst_unitLower,subst_mul,subst_unit]
  have k := lt_of_le_of_lt hi b
  refine (lower_pivot (A := Syn.shift L) (le_trans Common.one_le_two hp) h k b ?_).eqSymm.eqTrans ?_
  · ipra_enter [hj,c] with [r] using [subst_entry]
    exact le_lt_absurd _ (le_congr r.eqSymm (.eqRefl _) c) hj
  ipra_rw [a] using [subst_entry]
  exact unit_at hp k b

theorem lowerColumn_at (c : Γ ⊢[PRAAx] lowerColumn p d K j) (v : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] entry p d K i j ≐ eqb j i := by
  ipra_elim c at i with [v] using [lowerColumn,subst_entry]

private theorem sameHead_term {k : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] sameHead p d A B) (c : Γ ⊢[PRAAx] lowerColumn p d K (pred d))
    (hi : Γ ⊢[PRAAx] lt (succ i) d) (hj : Γ ⊢[PRAAx] lt j d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry p d K i k * entry p d A k j ≐ entry p d K i k * entry p d B k j := by
  ipra_cases (lt_or_eq_of_le hk) as [small,last] with [hp,h,c,hi,hj,hk]
  · exact congrMul (.eqRefl _) (same_row_entry hp hk hk hj (sameHead_at h small))
  have r := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hk)
  have e := succ_inj (last.eqTrans r)
  have t : _ ⊢[PRAAx] lt i (pred d) := Order.le_of_lt_succ (lt_congr (.eqRefl _) r hi)
  have v := le_of_lt t
  have b := (lowerColumn_at c v).eqTrans (eqb_of_ne (.impI ((Common.ne_of_lt t).wk.impE Prf.hyp0.eqSymm)))
  ipra_rw [e,b,IPRA.zero_mul,IPRA.zero_mul] using [subst_entry]

theorem sameHead_left (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] sameHead p d A B) (c : Γ ⊢[PRAAx] lowerColumn p d K (pred d)) :
    Γ ⊢[PRAAx] sameHead p d (mul p d d d K A) (mul p d d d K B) := by
  unfold sameHead
  ipra_enter [hi] with [hp,h,c] using [subst_row,subst_mul,subst_sameHead,subst_lowerColumn]
  refine ext hp (column_size _ _ _ hp) (column_size _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hz,hj] with [hp,h,c,hi] using [subst_entry,subst_row,subst_mul,subst_sameHead,subst_lowerColumn]
  ipra_rw [le_antisymm (Order.le_of_lt_succ hz) (zero_le _)] using [subst_entry]
  have a := le_of_lt hi
  refine (row_at _ hp a hj).eqTrans (Prf.eqTrans ?_ (row_at _ hp a hj).eqSymm)
  refine (mul_at _ _ _ hp a hj).eqTrans (Prf.eqTrans (congrAp2 remF ?_ (.eqRefl _))
    (mul_at _ _ _ hp a hj).eqSymm)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,h,c,hi,hj] using [subst_args,subst_sameHead,subst_lowerColumn]
  exact (factor_at _ _ _ _ _ _ _ _).eqTrans ((sameHead_term hp h c hi hj hk).eqTrans
    (factor_at _ _ _ _ _ _ _ _).eqSymm)

theorem sameHead_right (L : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] sameHead p d A B) :
    Γ ⊢[PRAAx] sameHead p d (mul p d d d A L) (mul p d d d B L) := by
  unfold sameHead
  ipra_enter [hi] with [hp,h] using [subst_row,subst_mul,subst_sameHead]
  have a := le_of_lt hi
  exact (row_mul _ _ _ _ hp a).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (sameHead_at h hi)).eqTrans
    (row_mul _ _ _ _ hp a).eqSymm)

theorem sameHead_conjugate (L : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (h : Γ ⊢[PRAAx] sameHead p d A B) (c : Γ ⊢[PRAAx] lowerColumn p d K (pred d)) :
    Γ ⊢[PRAAx] sameHead p d (conjugate p d K L A) (conjugate p d K L B) :=
  sameHead_right _ hp (sameHead_left hp h c)

#print axioms lower_inverse_last
#print axioms sameHead_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
