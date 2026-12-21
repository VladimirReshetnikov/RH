import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Core.SumSplit
import IPRADerivations.Foundations.GuardedTotalization

/-! # Count and locate set bits

The prefix sum also applies to arbitrary natural weights. A position selected by
`nthBitPos` has the requested prefix count when the input is binary.
The positive-index zero search uses only the total weight bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BitEnumeration

open_ipra
open GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Prefix sum `∑_{a < N} inst2 B a param` for any two-input term `B : PTm 2`. -/
def bitSum (B : PTm 2) (param N : PTm n) : PTm n := ap2 (sumF B) N param

@[simp] theorem subst_bitSum {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N : PTm n) :
    Syn.subst σ (bitSum B param N) = bitSum B (Syn.subst σ param) (Syn.subst σ N) := by
  simp only [bitSum, subst_ap2]

theorem bitSum_congr (B : PTm 2) {p₁ p₂ N₁ N₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) :
    Γ ⊢[PRAAx] bitSum B p₁ N₁ ≐ bitSum B p₂ N₂ :=
  congrAp2 (sumF B) hN hp

theorem bitSum_zero (B : PTm 2) (param : PTm n) :
    Γ ⊢[PRAAx] bitSum B param zero ≐ zero :=
  sum_zero B param

theorem bitSum_succ (B : PTm 2) (param t : PTm n) :
    Γ ⊢[PRAAx] bitSum B param (succ t) ≐ bitSum B param t + inst2 B t param :=
  sum_succ B t param

theorem bitSum_mono (B : PTm 2) (param : PTm n) {a b : PTm n} (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (bitSum B param a) (bitSum B param b) :=
  le_of_eq_add ((bitSum_congr B (.eqRefl param) (eq_add_of_le hab)).eqTrans
    (sum_split B a (monus b a) param))

theorem bitSum_zero_of_all_zero (B : PTm 2) (param N : PTm n)
    (hz : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶ inst2 B (var 0) (Syn.shift param) ≐ zero)) :
    Γ ⊢[PRAAx] bitSum B param N ≐ zero :=
  sum_zero_of_bounded B param N hz

/-! ## Select the position with a given prefix count -/

private theorem sel_congr {g g' a a' b b' : PTm n}
    (hg : Γ ⊢[PRAAx] g ≐ g') (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] sel g a b ≐ sel g' a' b' :=
  congrAdd (congrMul hg ha) (congrMul (congrMonus (.eqRefl _) hg) hb)

private def nthBitBase : PTm 1 := zero
private def nthBitStep (B : PTm 2) : PTm 3 :=
  let t := var 0; let acc := var 1; let param := fstT (var 2); let idx := sndT (var 2)
  sel (eqb (bitSum B param t) idx) (sel (eqb (inst2 B t param) one) t acc) acc

/-- Primitive-recursive index of the `idx`-th position `a < N` where `inst2 B a param ≐ one`. -/
def nthBitPrefix (B : PTm 2) (param idx t : PTm n) : PTm n :=
  ap2 (rec2 nthBitBase (nthBitStep B)) t (pairT param idx)

def nthBitPos (B : PTm 2) (param N idx : PTm n) : PTm n :=
  nthBitPrefix B param idx N

@[simp] theorem subst_nthBitPrefix {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param idx t : PTm n) :
    Syn.subst σ (nthBitPrefix B param idx t) =
      nthBitPrefix B (Syn.subst σ param) (Syn.subst σ idx) (Syn.subst σ t) := by
  simp only [nthBitPrefix, subst_ap2, subst_pairT]

@[simp] theorem subst_nthBitPos {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N idx : PTm n) :
    Syn.subst σ (nthBitPos B param N idx) =
      nthBitPos B (Syn.subst σ param) (Syn.subst σ N) (Syn.subst σ idx) :=
  subst_nthBitPrefix σ B param idx N

private theorem nthBitPrefix_succ (B : PTm 2) (param idx t : PTm n) :
    Γ ⊢[PRAAx] nthBitPrefix B param idx (succ t) ≐
      sel (eqb (bitSum B param t) idx)
        (sel (eqb (inst2 B t param) one) t (nthBitPrefix B param idx t))
        (nthBitPrefix B param idx t) := by
  have hs := rec2_succ (Γ := Γ) nthBitBase (nthBitStep B) t (pairT param idx)
  have hp : Γ ⊢[PRAAx] fstT (pairT param idx) ≐ param := fst_pair param idx
  have hi : Γ ⊢[PRAAx] sndT (pairT param idx) ≐ idx := snd_pair param idx
  simp only [nthBitStep, sel, subst_eqb, subst_bitSum, subst_inst2, subst_fstT, subst_sndT,
    PTm.subst_monus, PTm.subst_add, PTm.subst_mul, one, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hs
  exact hs.eqTrans (sel_congr (Common.congrEqb (bitSum_congr B hp (.eqRefl t)) hi)
    (sel_congr (Common.congrEqb (congrInst2 B (.eqRefl t) hp) (.eqRefl one)) (.eqRefl t) (.eqRefl _))
    (.eqRefl _))

/-- The accumulator is needed only once the count exceeds `idx`. When the count
first crosses that threshold, the new term is one and the old count is `idx`. -/
private theorem nth_step (B : PTm 2) (p idx t : PTm n)
    (bit : Γ ⊢[PRAAx] (inst2 B t p ≐ zero) ⋎ (inst2 B t p ≐ one))
    (ih : Γ ⊢[PRAAx] lt idx (bitSum B p t) ⟶
      lt (nthBitPrefix B p idx t) t ⋏ bitSum B p (nthBitPrefix B p idx t) ≐ idx ⋏
        inst2 B (nthBitPrefix B p idx t) p ≐ one)
    (hi : Γ ⊢[PRAAx] lt idx (bitSum B p (succ t))) :
    let a := nthBitPrefix B p idx (succ t)
    Γ ⊢[PRAAx] lt a (succ t) ⋏ bitSum B p a ≐ idx ⋏ inst2 B a p ≐ one := by
  intro a
  have step := nthBitPrefix_succ (Γ := Γ) B p idx t
  ipra_cases (lt_or_le idx (bitSum B p t)) as [early, late] with [step, bit, ih, hi]
  · have found := ih.impE early
    have keep := step.eqTrans (sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt early))))
    exact .andI (lt_congr keep.eqSymm (.eqRefl _) (lt_of_lt_of_le found.andE₁ (le_succ_self t)))
      (.andI ((bitSum_congr B (.eqRefl p) keep).eqTrans found.andE₂.andE₁)
        ((congrInst2 B keep (.eqRefl p)).eqTrans found.andE₂.andE₂))
  · ipra_cases bit as [off, marked] with [step, late, hi]
    · have same := (bitSum_succ B p t).eqTrans ((congrAdd (.eqRefl _) off).eqTrans (add_zero _))
      exact le_lt_absurd _ late (lt_congr (.eqRefl _) same hi)
    · have rise := (bitSum_succ B p t).eqTrans ((congrAdd (.eqRefl _) marked).eqTrans (succ_eq_add_one _).eqSymm)
      have rank := le_antisymm late (Order.le_of_lt_succ (lt_congr (.eqRefl _) rise hi))
      have hit := step.eqTrans ((sel_one (eqb_of_eq rank)).eqTrans (sel_one (eqb_of_eq marked)))
      exact .andI (lt_congr hit.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_refl t)))
        (.andI ((bitSum_congr B (.eqRefl p) hit).eqTrans rank) ((congrInst2 B hit (.eqRefl p)).eqTrans marked))

theorem nthBitPos_spec (B : PTm 2) (param N idx : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (hidx : Γ ⊢[PRAAx] lt idx (bitSum B param N)) :
    let pos := nthBitPos B param N idx
    Γ ⊢[PRAAx] lt pos N ⋏ bitSum B param pos ≐ idx ⋏ inst2 B pos param ≐ one := by
  intro pos
  have valid : Γ ⊢[PRAAx] lt idx (bitSum B param N) ⟶
      lt (nthBitPrefix B param idx N) N ⋏ bitSum B param (nthBitPrefix B param idx N) ≐ idx ⋏
        inst2 B (nthBitPrefix B param idx N) param ≐ one := by
    ipra_induct_upto N using [subst_bitSum, subst_nthBitPrefix, subst_inst2]
    · exact .impI (le_lt_absurd _ (Common.le_of_eq_zero (bitSum_zero B param)) Prf.hyp0)
    · ipra_step [ih, ht] using [subst_bitSum, subst_nthBitPrefix, subst_inst2]
      have bit := hbits.allOpen.wk.wk.impE ht
      exact .impI (nth_step B _ _ _ bit.wk ih.wk Prf.hyp0)
  exact valid.impE hidx

theorem nthBitPos_strict_mono (B : PTm 2) (param N idx₁ idx₂ : PTm n)
    (hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (h12 : Γ ⊢[PRAAx] lt idx₁ idx₂) (h2N : Γ ⊢[PRAAx] lt idx₂ (bitSum B param N)) :
    Γ ⊢[PRAAx] lt (nthBitPos B param N idx₁) (nthBitPos B param N idx₂) := by
  have hs1 := nthBitPos_spec B param N idx₁ hbits (Order.lt_trans h12 h2N)
  have hs2 := nthBitPos_spec B param N idx₂ hbits h2N
  ipra_cases (lt_or_le (nthBitPos B param N idx₁) (nthBitPos B param N idx₂))
    as [ok, rev] with [hs1, hs2, h12]
  · exact ok
  · exact le_lt_absurd _ (le_congr hs2.andE₂.andE₁ hs1.andE₂.andE₁ (bitSum_mono B param rev)) h12

/-! ## Find a positive index of weight zero -/

private def goodUnitBase : PTm 1 := one
private def goodUnitStep (B : PTm 2) : PTm 3 :=
  let t := var 0; let acc := var 1; let param := var 2
  sel (sg (monus t acc)) acc (sel (eqb t zero) one (sel (eqb (inst2 B t param) zero) t (succ t)))

def goodUnitPrefix (B : PTm 2) (param t : PTm n) : PTm n :=
  ap2 (rec2 goodUnitBase (goodUnitStep B)) t param

def firstGoodUnit (B : PTm 2) (param N : PTm n) : PTm n :=
  goodUnitPrefix B param N

@[simp] theorem subst_goodUnitPrefix {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param t : PTm n) :
    Syn.subst σ (goodUnitPrefix B param t) = goodUnitPrefix B (Syn.subst σ param) (Syn.subst σ t) := by
  simp only [goodUnitPrefix, subst_ap2]

@[simp] theorem subst_firstGoodUnit {l : ℕ} (σ : Fin n → PTm l) (B : PTm 2) (param N : PTm n) :
    Syn.subst σ (firstGoodUnit B param N) = firstGoodUnit B (Syn.subst σ param) (Syn.subst σ N) :=
  subst_goodUnitPrefix σ B param N

private theorem goodUnitPrefix_succ (B : PTm 2) (param t : PTm n) :
    Γ ⊢[PRAAx] goodUnitPrefix B param (succ t) ≐
      sel (sg (monus t (goodUnitPrefix B param t))) (goodUnitPrefix B param t)
        (sel (eqb t zero) one (sel (eqb (inst2 B t param) zero) t (succ t))) := by
  simpa only [goodUnitPrefix, goodUnitStep, sel, sg, subst_eqb, subst_inst2,
    PTm.subst_succ, PTm.subst_zero, PTm.subst_monus, PTm.subst_add, PTm.subst_mul,
    one, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using
    rec2_succ (Γ := Γ) goodUnitBase (goodUnitStep B) t param

private theorem good_step (B : PTm 2) (p t : PTm n)
    (ih : Γ ⊢[PRAAx] le one t ⟶
      (goodUnitPrefix B p t ≐ t ⋏ le t (bitSum B p t + one)) ⋎
      (le one (goodUnitPrefix B p t) ⋏ lt (goodUnitPrefix B p t) t ⋏ inst2 B (goodUnitPrefix B p t) p ≐ zero)) :
    let u := goodUnitPrefix B p (succ t)
    Γ ⊢[PRAAx] (u ≐ succ t ⋏ le (succ t) (bitSum B p (succ t) + one)) ⋎
      (le one u ⋏ lt u (succ t) ⋏ inst2 B u p ≐ zero) := by
  intro u
  have step := goodUnitPrefix_succ (Γ := Γ) B p t
  ipra_cases (zero_or_succ t) as [hz, hs] with [ih, step]
  · have small := Common.le_of_eq_zero (b := goodUnitPrefix B p t) hz
    have off := (Common.congrSg small).eqTrans sg_zero
    have initial := step.eqTrans ((sel_zero off).eqTrans ((sel_one (eqb_of_eq hz)).eqTrans (congrSucc hz).eqSymm))
    exact .orI₁ (.andI initial (le_congr (congrSucc hz).eqSymm (.eqRefl _) (le_add_left one _)))
  · have ht := Order.zero_lt_of_eq_succ hs
    ipra_cases (ih.impE ht) as [pending, found] with [ht, step]
    · have off := (Common.congrSg (Order.le_of_eq pending.andE₁.eqSymm)).eqTrans sg_zero
      have check := step.eqTrans ((sel_zero off).eqTrans
        (sel_zero (eqb_of_ne (Order.ne_symm (Common.ne_of_lt ht)))))
      ipra_cases (eq_or_ne (inst2 B t p) zero) as [z, nz] with [ht, pending, check]
      · have hit := check.eqTrans (sel_one (eqb_of_eq z))
        exact .orI₂ (.andI (le_congr (.eqRefl _) hit.eqSymm ht)
          (.andI (lt_congr hit.eqSymm (.eqRefl _) (Order.lt_succ_of_le (le_refl t)))
            ((congrInst2 B hit (.eqRefl p)).eqTrans z)))
      · have skip := check.eqTrans (sel_zero (eqb_of_ne nz))
        have pos := Order.lt_of_le_of_ne (zero_le _) (Order.ne_symm nz)
        have bound := le_trans pending.andE₂
          (le_congr (.eqRefl _) (bitSum_succ B p t).eqSymm (add_le_add_left _ pos))
        exact .orI₁ (.andI skip (le_congr (succ_eq_add_one t).eqSymm (.eqRefl _) (add_le_add_right one bound)))
    · have early := found.andE₂.andE₁
      have keep := step.eqTrans (sel_one (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ early)))
      exact .orI₂ (.andI (le_congr (.eqRefl _) keep.eqSymm found.andE₁)
        (.andI (lt_congr keep.eqSymm (.eqRefl _) (lt_of_lt_of_le early (le_succ_self t)))
          ((congrInst2 B keep (.eqRefl p)).eqTrans found.andE₂.andE₂)))

/-- If the total weight is strictly below `N−1`, the search finds an index in
`[1,N)` of weight zero. Each skipped positive index contributes at least one. -/
theorem firstGoodUnit_of_sum_lt (B : PTm 2) (param N : PTm n)
    (hroom : Γ ⊢[PRAAx] lt (bitSum B param N + one) N) :
    let u := firstGoodUnit B param N
    Γ ⊢[PRAAx] le one u ⋏ lt u N ⋏ inst2 B u param ≐ zero := by
  intro u
  have valid : Γ ⊢[PRAAx] le one N ⟶
      (goodUnitPrefix B param N ≐ N ⋏ le N (bitSum B param N + one)) ⋎
      (le one (goodUnitPrefix B param N) ⋏ lt (goodUnitPrefix B param N) N ⋏
        inst2 B (goodUnitPrefix B param N) param ≐ zero) := by
    ipra_induct N using [subst_goodUnitPrefix, subst_bitSum, subst_inst2]
    · exact .impI (lt_irrefl zero _ Prf.hyp0)
    · ipra_step [ih] using [subst_goodUnitPrefix, subst_bitSum, subst_inst2]
      exact .impI (good_step B _ _ ih.wk)
  have pos := le_trans (le_add_left one (bitSum B param N)) (le_of_lt hroom)
  exact .orE (valid.impE pos) (le_lt_absurd _ Prf.hyp0.andE₂ hroom.wk) Prf.hyp0

/-- The binary special case with its original argument order. -/
@[deprecated_arg hbits _hbits (since := "2026-12-21")]
theorem firstGoodUnit_spec (B : PTm 2) (param N : PTm n)
    (_hbits : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (inst2 B (var 0) (Syn.shift param) ≐ zero) ⋎ (inst2 B (var 0) (Syn.shift param) ≐ one)))
    (hroom : Γ ⊢[PRAAx] lt (bitSum B param N + one) N) :
    let u := firstGoodUnit B param N
    Γ ⊢[PRAAx] le one u ⋏ lt u N ⋏ inst2 B u param ≐ zero :=
  firstGoodUnit_of_sum_lt B param N hroom

#print axioms bitSum_mono
#print axioms nthBitPos_spec
#print axioms nthBitPos_strict_mono
#print axioms firstGoodUnit_of_sum_lt
#print axioms firstGoodUnit_spec

end LeanProofs.IPRA.Foundations.BitEnumeration
