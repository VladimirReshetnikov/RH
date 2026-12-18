import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCorrection

/-! # Transposition of rectangular residue matrices -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m l k i j A B : PTm n}

def transposeBody : PTm 3 :=
  entry (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def transpose (p m k A : PTm n) :=
  pack transposeBody p k m (pairT p (pairT m A))

ipra_subst transpose [subst_pack]

theorem transpose_eq (p m k : PTm n) (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] transpose p m k A ≐ transpose p m k B := by
  ipra_rw [h] using [subst_transpose]

theorem transpose_lt (m k A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (transpose p m k A) (size p k m) := pack_lt _ _ _ _ hp

theorem transpose_at (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry p k (transpose p m k A) i j ≐ entry p m A j i := by
  have e : Γ ⊢[PRAAx] inst3 transposeBody j i (pairT p (pairT m A)) ≐ entry p m A j i := by
    ipra_eval [transposeBody,subst_entry]
  exact (pack_at _ _ hp hi hj).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans
    (rem_of_lt (Common.pos_of_one_le hp) (entry_lt _ _ _ _ hp)))

theorem transpose_transpose (hp : Γ ⊢[PRAAx] le one p) (ha : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] transpose p k m (transpose p m k A) ≐ A := by
  refine ext hp (transpose_lt _ _ _ hp) ha ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_transpose]
  exact (transpose_at _ hp hi hj).eqTrans (transpose_at _ hp hj hi)

theorem transpose_add (m k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] transpose p m k (add p m k A B) ≐
      add p k m (transpose p m k A) (transpose p m k B) := by
  refine ext hp (transpose_lt _ _ _ hp) (add_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_transpose,subst_add]
  refine (transpose_at _ hp hi hj).eqTrans ((add_at _ _ hp hj hi).eqTrans ?_)
  exact ((add_at _ _ hp hi hj).eqTrans (congrAp2 remF
    (congrAdd (transpose_at _ hp hi hj) (transpose_at _ hp hi hj)) (.eqRefl _))).eqSymm

theorem transpose_dot (l A B : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] dot p k l (transpose p l k B) (transpose p m l A) i j ≐ dot p m l A B j i := by
  unfold dot
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] with [hp,hi,hj] using [subst_args,subst_transpose]
  refine (factor_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (factor_at _ _ _ _ _ _ _ _).eqSymm)
  exact (congrMul (transpose_at _ hp hi ha) (transpose_at _ hp ha hj)).eqTrans (IPRA.mul_comm _ _)

theorem transpose_mul (m l k A B : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] transpose p m k (mul p m l k A B) ≐
      mul p k l m (transpose p l k B) (transpose p m l A) := by
  refine ext hp (transpose_lt _ _ _ hp) (mul_lt _ _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp] using [subst_entry,subst_transpose,subst_mul]
  refine (transpose_at _ hp hi hj).eqTrans ((mul_at _ _ _ hp hj hi).eqTrans ?_)
  exact ((mul_at _ _ _ hp hi hj).eqTrans
    (congrAp2 remF (transpose_dot _ _ _ hp hi hj) (.eqRefl _))).eqSymm

theorem transpose_unit (k : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] transpose p k k (unit p k) ≐ unit p k := by
  have h := le_trans Common.one_le_two hp
  refine ext h (transpose_lt _ _ _ h) (unit_lt _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [subst_entry,subst_transpose,subst_unit]
  refine (transpose_at _ h hi hj).eqTrans ((unit_at hp hj hi).eqTrans
    (Prf.eqTrans ?_ (unit_at hp hi hj).eqSymm))
  exact Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm)

theorem unit_mul (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] lt A (size p m k)) :
    Γ ⊢[PRAAx] mul p m m k (unit p m) A ≐ A := by
  have h := le_trans Common.one_le_two hp
  refine (transpose_transpose h (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans (Prf.eqTrans ?_
    (transpose_transpose h ha))
  exact transpose_eq _ _ _ ((transpose_mul _ _ _ _ _ h).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (transpose_unit _ hp)).eqTrans (mul_unit hp (transpose_lt _ _ _ h))))

#print axioms transpose_transpose
#print axioms transpose_add
#print axioms transpose_mul
#print axioms unit_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
