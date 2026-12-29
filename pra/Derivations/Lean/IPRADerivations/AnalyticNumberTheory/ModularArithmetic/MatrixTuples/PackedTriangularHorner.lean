import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterBlock
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarEntry

/-! # Block-triangular Horner evaluation and zero-corner polynomials

For any modulus `p ≥ 2` and split `N = m + t`:
* `horner_triangular`: evaluating a polynomial `F` by Horner's rule on the
  block upper-triangular matrix `triangular p N m t W X T` yields
  `triangular p N m t (horner F W) (divided F W X T) (horner F T)`.
* `keepsLineZero_product`: matrices with zero upper-left block are closed
  under multiplication.
* `keepsLineZero_horner_blocks` and `keepsLineZero_cofactor_kills`: if a
  polynomial `F` of degree `k + 1` vanishes on `triangular p N m t zero X T`,
  then its constant term vanishes modulo `p` (when `m = 1`), `F` vanishes on
  `T`, and when `T` is left-invertible its degree-dropped cofactor vanishes on
  `T` as well. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (coef_zero_word)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N k m t D X T E Y U L R y : PTm n} {F : PTm 2}

private theorem eq_zero_of_lt_size_zero {a b A : PTm n} (_hp : Γ ⊢[PRAAx] le one p)
    (hsz : Γ ⊢[PRAAx] size p a b ≐ one) (ha : Γ ⊢[PRAAx] lt A (size p a b)) :
    Γ ⊢[PRAAx] A ≐ zero := by
  have h1 : Γ ⊢[PRAAx] lt A one := lt_congr (.eqRefl _) hsz ha
  exact le_antisymm (Common.le_of_lt_succ h1) (zero_le A)

theorem horner_lt (F : PTm 2) (m W y k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (horner F p m W y k) (size p m m) := by
  ipra_induct k using [subst_horner, subst_size]
  · ipra_rw [horner_zero]
    exact zero_lt _ _ hp
  · ipra_step [_ih] with [hp] using [subst_horner, subst_size]
    ipra_rw [horner_succ]
    unfold hornerStep
    exact add_lt _ _ _ _ hp

theorem divided_lt (F : PTm 2) (m t W X T y k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (divided F p m t W X T y k) (size p m t) := by
  ipra_induct k using [subst_divided, subst_size]
  · ipra_rw [divided_zero]
    exact zero_lt _ _ hp
  · ipra_step [_ih] with [hp] using [subst_divided, subst_size]
    ipra_rw [divided_succ]
    unfold dividedStep
    exact add_lt _ _ _ _ hp

theorem vertical_zero (p m t d : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] vertical p m t d zero zero ≐ zero := by
  refine (vertical_of_rows hp hn (zero_lt N d hp) (zero_lt m d hp) (zero_lt t d hp) ?_ ?_).eqSymm
  · unfold matchesRows matchesRow
    ipra_enter [hi, hj] with [hp] using [subst_entry]
    exact (coef_zero_word hp _).eqTrans (coef_zero_word hp _).eqSymm
  · unfold matchesRows matchesRow
    ipra_enter [hi, hj] with [hp] using [subst_entry]
    exact (coef_zero_word hp _).eqTrans (coef_zero_word hp _).eqSymm

private theorem offset_lt' {a b i : PTm n} (hn : Γ ⊢[PRAAx] k ≐ a + b)
    (hi : Γ ⊢[PRAAx] lt i k) (ha : Γ ⊢[PRAAx] le a i) :
    Γ ⊢[PRAAx] lt (monus i a) b := by
  ipra_le! with [hn, hi, eq_add_of_le ha]

private theorem entry_congr_col {A j j' i : PTm n} (h : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] entry p N A i j ≐ entry p N A i j' := by
  unfold entry Foundations.RuntimePermutationWords.digit
  exact congrAp2 remF
    (congrAp2 quoF (.eqRefl A) (congrAp2 powF (congrAdd (congrMul h (.eqRefl N)) (.eqRefl i)) (.eqRefl p)))
    (.eqRefl p)

theorem horizontal_add {L₁ L₂ R₁ R₂ : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (hk : Γ ⊢[PRAAx] k ≐ m + t)
    (hl₁ : Γ ⊢[PRAAx] lt L₁ (size p N m)) (hl₂ : Γ ⊢[PRAAx] lt L₂ (size p N m))
    (_hr₁ : Γ ⊢[PRAAx] lt R₁ (size p N t)) (_hr₂ : Γ ⊢[PRAAx] lt R₂ (size p N t)) :
    Γ ⊢[PRAAx] add p N k (horizontal p N m L₁ R₁) (horizontal p N m L₂ R₂) ≐
      horizontal p N m (add p N m L₁ L₂) (add p N t R₁ R₂) := by
  have hlt := horizontal_lt hk (add_lt N m L₁ L₂ hp) (add_lt N t R₁ R₂ hp)
  refine ext hp (add_lt N k _ _ hp) hlt ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hp, hk, hl₁, hl₂] using
    [subst_size, subst_entry, subst_add, subst_horizontal]
  ipra_scope [j, i] sh Δ
  ipra_cases lt_or_le j (sh m) as [left, right] with [hp, hk, hl₁, hl₂, hi, hj]
  · refine (add_at _ _ hp hi hj).eqTrans ?_
    refine (congrAp2 remF (congrAdd (horizontal_left _ _ hp hi left)
      (horizontal_left _ _ hp hi left)) (.eqRefl _)).eqTrans ?_
    exact (add_at _ _ hp hi left).eqSymm.eqTrans (horizontal_left _ _ hp hi left).eqSymm
  · have jeq := eq_add_of_le right
    have hr := offset_lt' hk hj right
    refine (add_at _ _ hp hi hj).eqTrans ?_
    have e1 := (entry_congr_col (p := sh p) (N := sh N)
      (A := horizontal (sh p) (sh N) (sh m) (sh L₁) (sh R₁)) (i := i) jeq).eqTrans
      (horizontal_right (sh R₁) (monus j (sh m)) hp hl₁ hi)
    have e2 := (entry_congr_col (p := sh p) (N := sh N)
      (A := horizontal (sh p) (sh N) (sh m) (sh L₂) (sh R₂)) (i := i) jeq).eqTrans
      (horizontal_right (sh R₂) (monus j (sh m)) hp hl₂ hi)
    have e3 := (entry_congr_col (p := sh p) (N := sh N)
      (A := horizontal (sh p) (sh N) (sh m)
        (add (sh p) (sh N) (sh m) (sh L₁) (sh L₂))
        (add (sh p) (sh N) (sh t) (sh R₁) (sh R₂))) (i := i) jeq).eqTrans
      (horizontal_right (add (sh p) (sh N) (sh t) (sh R₁) (sh R₂))
        (monus j (sh m)) hp (add_lt _ _ _ _ hp) hi)
    exact (congrAp2 remF (congrAdd e1 e2) (.eqRefl _)).eqTrans
      ((add_at _ _ hp hi hr).eqSymm.eqTrans e3.eqSymm)

theorem triangular_add (D X T E Y U : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] add p N N (triangular p N m t D X T) (triangular p N m t E Y U) ≐
      triangular p N m t (add p m m D E) (add p m t X Y) (add p t t T U) := by
  unfold triangular
  refine (horizontal_add hp hn (vertical_lt m D zero hp hn) (vertical_lt m E zero hp hn)
    (vertical_lt t X T hp hn) (vertical_lt t Y U hp hn)).eqTrans ?_
  refine horizontal_eq p N m ?_ (vertical_add t X T Y U hp hn)
  exact (vertical_add m D zero E zero hp hn).eqTrans
    (vertical_eq p m t m (.eqRefl _) (add_zero hp (zero_lt t m hp)))

theorem triangular_zero (p N m t : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] triangular p N m t zero zero zero ≐ zero := by
  unfold triangular
  exact (horizontal_eq p N m (vertical_zero p m t m hp hn)
    (vertical_zero p m t t hp hn)).eqTrans (horizontal_zero p N m)

theorem triangular_scalarMatrix (h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] triangular p N m t (scalarMatrix p m h) zero (scalarMatrix p t h) ≐
      scalarMatrix p N h := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct h using [subst_triangular, subst_scalarMatrix]
  · ipra_rw [scalarMatrix_zero, scalarMatrix_zero, scalarMatrix_zero] using [subst_triangular]
    exact triangular_zero p N m t h1 hn
  · ipra_step [ih] with [hp, hn] using [subst_triangular, subst_scalarMatrix]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [scalarMatrix_succ, scalarMatrix_succ, scalarMatrix_succ] using [subst_triangular]
    refine (triangular_eq (Syn.shift p) (Syn.shift N) (Syn.shift m) (Syn.shift t) (.eqRefl _)
      (add_zero h1' (zero_lt (Syn.shift m) (Syn.shift t) h1')).eqSymm (.eqRefl _)).eqTrans ?_
    exact (triangular_add _ _ _ _ _ _ h1' hn).eqSymm.eqTrans
      (add_eq _ _ _ ih (triangular_identity hp hn))

theorem horner_triangular (F : PTm 2) (W X T y k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] horner F p N (triangular p N m t W X T) y k ≐
      triangular p N m t (horner F p m W y k) (divided F p m t W X T y k) (horner F p t T y k) := by
  have h1 := le_trans Common.one_le_two hp
  ipra_induct k using [subst_horner, subst_triangular, subst_divided]
  · ipra_rw [horner_zero, horner_zero, horner_zero, divided_zero] using [subst_triangular]
    exact (triangular_zero p N m t h1 hn).eqSymm
  · ipra_step [ih] with [hp, hn] using [subst_horner, subst_triangular, subst_divided]
    have h1' := le_trans Common.one_le_two hp
    ipra_rw [horner_succ, horner_succ, horner_succ, divided_succ] using [subst_triangular]
    unfold hornerStep dividedStep
    refine (add_eq _ _ _ (mul_eq _ _ _ _ (.eqRefl _) ih)
      (triangular_scalarMatrix _ hp hn).eqSymm).eqTrans ?_
    exact (add_eq _ _ _ (triangular_product _ _ _ _ _ _ hp hn) (.eqRefl _)).eqTrans
      ((triangular_add _ _ _ _ _ _ h1' hn).eqTrans
        (triangular_eq _ _ _ _ (.eqRefl _) (add_zero h1' (add_lt _ _ _ _ h1')) (.eqRefl _)))

theorem horner_on_zero (F : PTm 2) (m y k : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] horner F p m zero y (succ k) ≐ scalarMatrix p m (inst2 F k y) := by
  ipra_rw [horner_succ]
  unfold hornerStep
  exact (add_eq p m m (zero_mul_matrix m m m _ hp) (.eqRefl _)).eqTrans
    ((add_comm m m _ _ hp).eqTrans (add_zero hp (scalarMatrix_lt m _ hp)))

theorem horner_zero_const_factor (F : PTm 2) (m W y k : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hc : Γ ⊢[PRAAx] scalarMatrix p m (inst2 F k y) ≐ zero) :
    Γ ⊢[PRAAx] horner F p m W y (succ k) ≐ mul p m m m W (horner F p m W y k) := by
  ipra_rw [horner_succ]
  unfold hornerStep
  exact (add_eq p m m (.eqRefl _) hc).eqTrans (add_zero hp (mul_lt m m m _ _ hp))

theorem keepsLineZero_product (X₁ T₁ X₂ T₂ : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ m + t) :
    Γ ⊢[PRAAx] mul p N N N (triangular p N m t zero X₁ T₁) (triangular p N m t zero X₂ T₂) ≐
      triangular p N m t zero (mul p m t t X₁ T₂) (mul p t t t T₁ T₂) := by
  have h1 := le_trans Common.one_le_two hp
  refine (triangular_product zero X₁ T₁ zero X₂ T₂ hp hn).eqTrans ?_
  refine triangular_eq p N m t (zero_mul_matrix m m m zero h1) ?_ (.eqRefl _)
  exact (add_eq p m t (zero_mul_matrix m m t _ h1) (.eqRefl _)).eqTrans
    ((add_comm m t _ _ h1).eqTrans (add_zero h1 (mul_lt m t t _ _ h1)))

theorem scalarMatrix_entry (m h i j : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry p m (scalarMatrix p m h) i j ≐ rem (eqb j i * h) p := by
  have h1 := le_trans Common.one_le_two hp
  have e := mul_scalarMatrix_at h hp (unit_lt m h1) hi hj
  have u := unit_mul hp (scalarMatrix_lt m h h1)
  ipra_rw [u.eqSymm] using [subst_entry]
  exact e.eqTrans (congrAp2 remF (congrMul (unit_at hp hi hj) (.eqRefl h)) (.eqRefl p))

theorem scalarMatrix_eq_zero_of_rem_zero (m h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] rem h p ≐ zero) :
    Γ ⊢[PRAAx] scalarMatrix p m h ≐ zero := by
  have h1 := le_trans Common.one_le_two hp
  refine ext h1 (scalarMatrix_lt m h h1) (zero_lt m m h1) ?_
  unfold agree sameColumn
  ipra_enter [hj, hi] with [hp, hr] using [subst_size, subst_entry, subst_scalarMatrix]
  ipra_scope [j, i] sh Δ
  have h1' := le_trans Common.one_le_two hp
  refine (scalarMatrix_entry _ _ _ _ hp hi hj).eqTrans ?_
  refine (Prf.eqTrans ?_ (coef_zero_word h1' _).eqSymm)
  ipra_cases eq_or_ne j i as [eqji, neji] with [hp, hr]
  · ipra_rw [eqb_of_eq eqji, IPRA.one_mul _]
    exact hr
  · ipra_rw [eqb_of_ne neji, IPRA.zero_mul]
    exact GRH.rem_zero_left h1'.wk

theorem rem_zero_of_scalarMatrix_zero (m h : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hm : Γ ⊢[PRAAx] le one m) (hz : Γ ⊢[PRAAx] scalarMatrix p m h ≐ zero) :
    Γ ⊢[PRAAx] rem h p ≐ zero := by
  have h1 := le_trans Common.one_le_two hp
  have h0 : Γ ⊢[PRAAx] lt zero m := lt_of_le_of_lt (zero_le zero) hm
  have e := scalarMatrix_entry m h zero zero hp h0 h0
  ipra_rw [hz] at e using [subst_entry]
  have z := (coef_zero_word h1 _).eqSymm.eqTrans e
  ipra_rw [eqb_of_eq (.eqRefl zero), IPRA.one_mul _] at z
  exact z.eqSymm

theorem keepsLineZero_horner_blocks (F : PTm 2) (X T y k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hz : Γ ⊢[PRAAx] horner F p N (triangular p N m t zero X T) y (succ k) ≐ zero) :
    Γ ⊢[PRAAx] scalarMatrix p m (inst2 F k y) ≐ zero ⋏
      horner F p t T y (succ k) ≐ zero := by
  have h1 := le_trans Common.one_le_two hp
  have tri := (horner_triangular F zero X T y (succ k) hp hn).eqSymm.eqTrans
    (hz.eqTrans (triangular_zero p N m t h1 hn).eqSymm)
  unfold triangular at tri
  have cols := horizontal_components hp
    (vertical_lt m _ zero h1 hn) (vertical_lt t _ _ h1 hn)
    (vertical_lt m zero zero h1 hn) (vertical_lt t zero zero h1 hn) tri
  have left := vertical_components h1
    (horner_lt F m zero y (succ k) h1) (zero_lt t m h1)
    (zero_lt m m h1) (zero_lt t m h1) cols.andE₁
  have right := vertical_components h1
    (divided_lt F m t zero X T y (succ k) h1) (horner_lt F t T y (succ k) h1)
    (zero_lt m t h1) (zero_lt t t h1) cols.andE₂
  exact .andI ((horner_on_zero F m y k h1).eqSymm.eqTrans left.andE₁) right.andE₂

theorem keepsLineZero_cofactor_kills (F : PTm 2) (X T y k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m + t)
    (hm : Γ ⊢[PRAAx] le one m)
    (_ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hinv : Γ ⊢[PRAAx] mul p t t t L T ≐ unit p t)
    (hz : Γ ⊢[PRAAx] horner F p N (triangular p N m t zero X T) y (succ k) ≐ zero) :
    Γ ⊢[PRAAx] rem (inst2 F k y) p ≐ zero ⋏ horner F p t T y k ≐ zero := by
  have h1 := le_trans Common.one_le_two hp
  have blks := keepsLineZero_horner_blocks F X T y k hp hn hz
  have hrem := rem_zero_of_scalarMatrix_zero m (inst2 F k y) hp hm blks.andE₁
  have hst := scalarMatrix_eq_zero_of_rem_zero t (inst2 F k y) hp hrem
  have prod := (horner_zero_const_factor F t T y k h1 hst).eqSymm.eqTrans blks.andE₂
  have hlt := horner_lt F t T y k h1
  have cancel := (unit_mul hp hlt).eqSymm.eqTrans
    ((mul_eq p t t t hinv.eqSymm (.eqRefl _)).eqTrans
      ((mul_assoc t t t t L T _ h1).eqTrans
        ((mul_eq p t t t (.eqRefl L) prod).eqTrans (mul_zero t t t L h1))))
  exact .andI hrem cancel

#print axioms horner_lt
#print axioms divided_lt
#print axioms vertical_zero
#print axioms horizontal_add
#print axioms triangular_add
#print axioms triangular_zero
#print axioms triangular_scalarMatrix
#print axioms horner_triangular
#print axioms horner_on_zero
#print axioms horner_zero_const_factor
#print axioms keepsLineZero_product
#print axioms scalarMatrix_entry
#print axioms scalarMatrix_eq_zero_of_rem_zero
#print axioms rem_zero_of_scalarMatrix_zero
#print axioms keepsLineZero_horner_blocks
#print axioms keepsLineZero_cofactor_kills

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
