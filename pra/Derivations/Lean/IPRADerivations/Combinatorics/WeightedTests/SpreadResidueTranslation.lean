import IPRADerivations.Combinatorics.WeightedTests.SpreadResiduePivot
import IPRADerivations.Combinatorics.WeightedTests.SpreadResidueShift
import IPRADerivations.Foundations.RadixUniqueness

/-! # Translation of vectors encoded in base q

Reduce each coordinate independently. Subtraction undoes addition
on the set of bounded words, even for a composite modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (rem_add_congr rem_rem')
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionRadix (eq_of_digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sumDigit : PTm 2 :=
  let q := fstT (var 1)
  let xy := sndT (var 1)
  rem (digit q (fstT xy) (var 0) + digit q (sndT xy) (var 0)) q

private def negDigit : PTm 2 :=
  offset (digit (fstT (var 1)) (sndT (var 1)) (var 0)) (fstT (var 1))

def plusVec (q k x y : PTm n) := packed sumDigit k (pairT q (pairT x y)) q
def negVec (q k y : PTm n) := packed negDigit k (pairT q y) q
def minusVec (q k x y : PTm n) := plusVec q k x (negVec q k y)

ipra_subst plusVec [subst_packed]
ipra_subst negVec [subst_packed]
ipra_subst minusVec

private theorem sumDigit_at (q x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 sumDigit i (pairT q (pairT x y)) ≐ rem (digit q x i + digit q y i) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q (pairT x y)] sumDigit ≐ _
  simp only [sumDigit,subst_ap2,PTm.subst_add,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_ap2,subst_digit]

private theorem negDigit_at (q y i : PTm n) :
    Γ ⊢[PRAAx] inst2 negDigit i (pairT q y) ≐ offset (digit q y i) q := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT q y] negDigit ≐ _
  simp only [negDigit,subst_offset,subst_digit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_offset,subst_digit]

private theorem sumDigit_lt (k x y : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 sumDigit (var 0) (Syn.shift (pairT q (pairT x y)))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  exact lt_congr (sumDigit_at _ _ _ _).eqSymm (.eqRefl _) (div_mod_at (Common.pos_of_one_le hq)).andE₂

private theorem negDigit_lt (k y : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      lt (inst2 negDigit (var 0) (Syn.shift (pairT q y))) (Syn.shift q)) := by
  ipra_enter [_hi] with [hq]
  exact lt_congr (negDigit_at _ _ _).eqSymm (.eqRefl _) (offset_lt _ hq)

theorem plusVec_lt (k x y : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (plusVec q k x y) (pw q k) :=
  packed_lt _ _ _ _ (sumDigit_lt k x y hq)

theorem negVec_lt (k y : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (negVec q k y) (pw q k) :=
  packed_lt _ _ _ _ (negDigit_lt k y hq)

theorem minusVec_lt (k x y : PTm n) {q : PTm n} (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lt (minusVec q k x y) (pw q k) :=
  plusVec_lt k x (negVec q k y) hq

theorem plusVec_at (x y : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (plusVec q k x y) i ≐ rem (digit q x i + digit q y i) q :=
  (packed_digit _ _ _ _ _ (sumDigit_lt k x y hq) hi).eqTrans (sumDigit_at _ _ _ _)

theorem negVec_at (y : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (negVec q k y) i ≐ offset (digit q y i) q :=
  (packed_digit _ _ _ _ _ (negDigit_lt k y hq) hi).eqTrans (negDigit_at _ _ _)

theorem minusVec_at (x y : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (minusVec q k x y) i ≐ rem (digit q x i + offset (digit q y i) q) q :=
  (plusVec_at _ _ hq hi).eqTrans (congrAp2 remF (congrAdd (.eqRefl _) (negVec_at y hq hi)) (.eqRefl _))

theorem minus_plus_digit (x y : PTm n) {q k i : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] digit q (minusVec q k (plusVec q k x y) y) i ≐ digit q x i := by
  let a := digit q x i
  let b := digit q y i
  have pos := Common.pos_of_one_le hq
  have e := (congrAp2 remF (plusVec_at x y hq hi) (.eqRefl q)).eqTrans (rem_rem' _ pos)
  have h := (offset_zero b hq).eqTrans (rem_zero q).eqSymm
  refine (minusVec_at _ _ hq hi).eqTrans ((rem_add_congr pos e (.eqRefl _)).eqTrans ?_)
  refine (congrAp2 remF (add_assoc a b (offset b q)) (.eqRefl _)).eqTrans ?_
  exact (rem_add_congr pos (.eqRefl _) h).eqTrans
    ((congrAp2 remF (add_zero _) (.eqRefl _)).eqTrans (rem_rem' _ pos))

theorem minus_plusVec (y : PTm n) {q k x : PTm n}
    (hq : Γ ⊢[PRAAx] le one q) (hx : Γ ⊢[PRAAx] lt x (pw q k)) :
    Γ ⊢[PRAAx] minusVec q k (plusVec q k x y) y ≐ x := by
  refine eq_of_digits q k _ _ hq (minusVec_lt _ _ _ hq) hx ?_
  have e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      digit (Syn.shift q) (Syn.shift (minusVec q k (plusVec q k x y) y)) (var 0) ≐
        digit (Syn.shift q) (Syn.shift x) (var 0)) := by
    ipra_enter [hi] with [hq] using [subst_digit,subst_minusVec,subst_plusVec]
    exact minus_plus_digit _ _ hq hi
  exact e.allOpen.wk.impE .hyp0

#print axioms plusVec_lt
#print axioms minusVec_lt
#print axioms minus_plusVec

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
