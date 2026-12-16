import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueDot

/-! # Applying a matrix of packed rows

Each output digit is the row pairing reduced modulo q. Both linearity
laws are equalities of the resulting packed vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_rems rem_mul_congr rem_rem')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowDigit (R : PTm 2) : PTm 2 :=
  let qk := fstT (var 1)
  let vz := sndT (var 1)
  rem (dot (fstT qk) (sndT qk) (inst2 R (var 0) (sndT vz)) (fstT vz)) (fstT qk)

def matVec (R : PTm 2) (q k v z : PTm n) :=
  packed (rowDigit R) k (pairT (pairT q k) (pairT v z)) q

ipra_subst matVec [subst_packed]

private theorem rowDigit_at (R : PTm 2) (q k v z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowDigit R) i (pairT (pairT q k) (pairT v z)) ≐
      rem (dot q k (inst2 R i z) v) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT (pairT q k) (pairT v z)] (rowDigit R) ≐ _
  simp only [rowDigit,subst_ap2,subst_dot,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_ap2,subst_dot,subst_inst2]

private theorem rowDigit_lt (R : PTm 2) (k v z : PTm n) {q : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 (rowDigit R) (var 0) (Syn.shift (pairT (pairT q k) (pairT v z)))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  exact lt_congr (rowDigit_at _ _ _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hq)).andE₂

theorem matVec_lt (R : PTm 2) (k v z : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (matVec R q k v z) (pw q k) :=
  packed_lt _ _ _ _ (rowDigit_lt R k v z hq)

theorem matVec_at (R : PTm 2) (v z : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (matVec R q k v z) i ≐ rem (dot q k (inst2 R i z) v) q :=
  (packed_digit _ _ _ _ _ (rowDigit_lt R k v z hq) hi).eqTrans (rowDigit_at _ _ _ _ _ _)

theorem digit_ext {q k x y : PTm n}
    (hq : Γ ⊢[PRAAx] le one q)
    (hx : Γ ⊢[PRAAx] lt x (pw q k)) (hy : Γ ⊢[PRAAx] lt y (pw q k))
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      digit (Syn.shift q) (Syn.shift x) (var 0) ≐ digit (Syn.shift q) (Syn.shift y) (var 0))) :
    Γ ⊢[PRAAx] x ≐ y :=
  eq_of_digits q k x y hq hx hy (h.allOpen.wk.impE .hyp0)

theorem dot_scaled_right (k x v a : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (dot q k x (scaled q k v a)) q ≐ rem (a * rem (dot q k x v) q) q := by
  refine (congrAp2 remF (dot_comm _ _ _ _) (.eqRefl _)).eqTrans ((dot_scaled _ _ _ _ hq).eqTrans ?_)
  exact rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _)
    ((congrAp2 remF (dot_comm _ _ _ _) (.eqRefl _)).eqTrans (rem_rem' _ (Common.pos_of_one_le hq)).eqSymm)

theorem matVec_scaled (R : PTm 2) (k v a z : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] matVec R q k (scaled q k v a) z ≐ scaled q k (matVec R q k v z) a := by
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (scaled_lt _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_matVec,subst_scaled]
  refine (matVec_at R _ _ hq hi).eqTrans (Prf.eqTrans ?_ (scaled_at _ _ hq hi).eqSymm)
  exact (dot_scaled_right _ _ _ _ hq).eqTrans
    (congrAp2 remF (congrMul (.eqRefl _) (matVec_at R _ _ hq hi).eqSymm) (.eqRefl _))

theorem dot_plus_right (k x v w : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (dot q k x (plusVec q k v w)) q ≐
      rem (rem (dot q k x v) q + rem (dot q k x w) q) q := by
  refine (congrAp2 remF (dot_comm _ _ _ _) (.eqRefl _)).eqTrans ((dot_plus _ _ _ _ hq).eqTrans ?_)
  exact (congrAp2 remF (congrAdd (dot_comm _ _ _ _) (dot_comm _ _ _ _)) (.eqRefl _)).eqTrans
    (rem_add_rems _ _ (Common.pos_of_one_le hq))

theorem matVec_plus (R : PTm 2) (k v w z : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] matVec R q k (plusVec q k v w) z ≐
      plusVec q k (matVec R q k v z) (matVec R q k w z) := by
  refine digit_ext hq (matVec_lt _ _ _ _ hq) (plusVec_lt _ _ _ hq) ?_
  ipra_enter [hi] with [hq] using [subst_digit,subst_matVec,subst_plusVec]
  refine (matVec_at R _ _ hq hi).eqTrans (Prf.eqTrans ?_ (plusVec_at _ _ hq hi).eqSymm)
  exact (dot_plus_right _ _ _ _ hq).eqTrans (congrAp2 remF
    (congrAdd (matVec_at R _ _ hq hi) (matVec_at R _ _ hq hi)).eqSymm (.eqRefl _))

#print axioms matVec_at
#print axioms matVec_scaled
#print axioms matVec_plus

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
