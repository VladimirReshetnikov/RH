import IPRADerivations.Foundations.SignedBalancedSums
import IPRADerivations.Foundations.SignedGram

/-! # Signed matrices with repeated rows and disjoint support

A label identifies the rows that agree. Rows with different labels
have disjoint support. The square of a column sum equals the sum
of the entry squares, each weighted by the size of its label fiber. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.Foundations.SignedFiberSquares

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : ZB3} {K D : PTm 2} {L G x i j g : PTm n}

def indicator (K : PTm 2) : PTm 2 :=
  eqb (fstT (var 1)) (sndB K)

def count (K : PTm 2) (L x i : PTm n) :=
  ap2 (sumF (indicator K)) L (pairT (inst2 K i x) x)

def sizes (K D : PTm 2) (L x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    count K (Syn.shift L) (Syn.shift x) (var 0) ≐ inst2 D (var 0) (Syn.shift x))

def pairTest (K : PTm 2) (A : ZB3) (x g i j : PTm n) :=
  ZT.eq (A.val i g x * A.val j g x)
    (ZT.sq (A.val i g x) * ZT.ofNat (eqb (inst2 K i x) (inst2 K j x)))

def rowTest (K : PTm 2) (A : ZB3) (L x g i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    pairTest K A (Syn.shift x) (Syn.shift g) (Syn.shift i) (var 0))

def columnTest (K : PTm 2) (A : ZB3) (L x g : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    rowTest K A (Syn.shift L) (Syn.shift x) (Syn.shift g) (var 0))

def tests (K : PTm 2) (A : ZB3) (L G x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift G) ⟶
    columnTest K A (Syn.shift L) (Syn.shift x) (var 0))

def weighted (D : PTm 2) (A : ZB3) : ZB3 :=
  let v := ZT.ofNat (inst2 D (var 0) (var 2)) * ZT.sq (A.val (var 0) (var 1) (var 2))
  ⟨v.pos,v.neg⟩

ipra_subst count [subst_inst2]
ipra_subst sizes [Syn.shift_subst,Syn.subst_shift,subst_count,subst_inst2]
ipra_subst pairTest [ZT.subst_eq,ZT.subst_mul,ZT.subst_sq,ZT.subst_ofNat,ZB3.subst_val,subst_inst2]
ipra_subst rowTest [Syn.shift_subst,Syn.subst_shift,subst_pairTest]
ipra_subst columnTest [Syn.shift_subst,Syn.subst_shift,subst_rowTest]
ipra_subst tests [Syn.shift_subst,Syn.subst_shift,subst_columnTest]

theorem indicator_at (K : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (indicator K) j (pairT i x) ≐ eqb i (inst2 K j x) := by
  unfold indicator inst2
  simp only [subst_eqb,subst_fstT,Syn.subst_var,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] eqb (fstT (pairT i x)) (inst2 (sndB K) j (pairT i x)) ≐ _
  rw [inst2_sndB]
  exact Common.congrEqb (fst_pair _ _) (congrInst2 K (.eqRefl _) (snd_pair _ _))

theorem weighted_at (D : PTm 2) (A : ZB3) (i g x : PTm n) :
    (weighted D A).val i g x = ZT.ofNat (inst2 D i x) * ZT.sq (A.val i g x) := by
  change (ZT.ofNat (inst2 D (var 0) (var 2)) * ZT.sq (A.val (var 0) (var 1) (var 2))).subst ![i,g,x] = _
  simp only [ZT.subst_mul,ZT.subst_ofNat,ZT.subst_sq,subst_inst2,ZB3.subst_val,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  rfl

theorem pair_of_same (h : Γ ⊢[PRAAx] inst2 K i x ≐ inst2 K j x)
    (a : Γ ⊢[PRAAx] ZT.eq (A.val i g x) (A.val j g x)) :
    Γ ⊢[PRAAx] pairTest K A x g i j := by
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_sq,ZT.toZ_ofNat,natEq (eqb_of_eq h),ZT.toZ_eq a]
  simp [_root_.pow_two]

theorem pair_of_distinct (h : Γ ⊢[PRAAx] neg (inst2 K i x ≐ inst2 K j x))
    (a : Γ ⊢[PRAAx] ZT.eq (A.val i g x) (ZT.ofNat zero) ⋎ ZT.eq (A.val j g x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] pairTest K A x g i j := by
  ipra_cases a as [left,right] with [h]
  · apply ZT.derive
    simp [ZT.toZ_eq left]
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_mul,ZT.toZ_ofNat,natEq (eqb_of_ne h),ZT.toZ_eq right]
  simp

theorem row_product (h : Γ ⊢[PRAAx] rowTest K A L x g i)
    (s : Γ ⊢[PRAAx] count K L x i ≐ inst2 D i x) :
    ZT.toZ Γ (A.val i g x) * ZT.toZ Γ (A.cols.val g (pairT L x)) =
      ZT.toZ Γ ((weighted D A).val i g x) := by
  have e : Γ ⊢[PRAAx] ZT.eq (A.val i g x * A.colBody.sum L (pairT g x))
      (ZT.sq (A.val i g x) * (ZB.ofNat (indicator K)).sum L (pairT (inst2 K i x) x)) := by
    apply ZB.scaled_sum_eq
    ipra_enter [hj] using [ZB3.subst_val,ZB.subst_val,ZT.subst_sq,subst_inst2]
    have b := ZT.toZ_eq (h.allOpen.wk.impE hj)
    apply ZT.derive
    rw [ZT.toZ_mul,ZT.toZ_eq (ZB3.colBody_val _ _ _ _),← ZT.toZ_mul]
    refine b.trans ?_
    simp only [ZT.toZ_mul,ZT.toZ_ofNat,ZB.toZ_val,ZB.ofNat,natEq (indicator_at _ _ _ _)]
    simp [inst2,Syn.shift]
  rw [ZT.toZ_eq (ZB3.cols_val _ _ _ _),← ZT.toZ_mul,ZT.toZ_eq e,weighted_at]
  unfold count at s
  rw [ZT.toZ_mul,ZT.toZ_mul,ZB.toZ_sum_ofNat,natEq s,ZT.toZ_ofNat,_root_.mul_comm]

theorem column_square (s : Γ ⊢[PRAAx] sizes K D L x) (h : Γ ⊢[PRAAx] columnTest K A L x g) :
    Γ ⊢[PRAAx] ZT.eq ((SignedGram.square A.cols).val g (pairT L x))
      ((weighted D A).cols.val g (pairT L x)) := by
  apply ZT.derive
  rw [SignedGram.square_at,ZT.toZ_sq,_root_.pow_two,ZT.toZ_eq (ZB3.cols_val (weighted D A) _ _ _)]
  symm
  rw [ZT.toZ_eq (ZB3.cols_val A _ _ _)]
  apply ZB.toZ_sum_scale
  ipra_enter [hi] using [ZB.subst_sum,ZB.subst_val]
  apply ZT.derive
  have q := row_product (h.allOpen.wk.impE hi) (s.allOpen.wk.impE hi)
  simp only [Syn.shift] at q
  rw [ZT.toZ_eq (ZB3.colBody_val _ _ _ _),← q,
    ZT.toZ_mul,ZT.toZ_eq (ZB3.colBody_val _ _ _ _),ZT.toZ_eq (ZB3.cols_val _ _ _ _),_root_.mul_comm]

#print axioms column_square

end LeanProofs.IPRA.Foundations.SignedFiberSquares
