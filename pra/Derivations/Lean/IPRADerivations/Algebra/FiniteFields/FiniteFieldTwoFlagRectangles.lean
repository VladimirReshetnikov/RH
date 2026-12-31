import IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCommonBasis
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OffsetOrder
import IPRADerivations.Foundations.BlockDigit

/-! # Rectangular cell-subset selection and concrete two-flag joint stabilizer in iPRA

General GRH-free module (zero direct or transitive `GRH/` imports; zero `sorryAx`;
standard Lean axioms only) building on `FiniteFieldTwoFlagCommonBasis` to extract
arbitrary rectangular sub-frames `[0, a) × [0, b)` from the lex-ordered 2D common
basis `P = twoFlagBasis F G p N r s zF zG`, prove exact dimension and spanning
identities for `F_a ∩ G_b`, `F_a`, and `G_b`, and establish the full concrete
two-flag joint-stabilizer equivalence over `conjugate p N L P A`:

1. `selectRect_width_eq`
2. `embedRectCoord_spec`
3. `restrictRectCoord_embed_eq`
4. `twoFlag_rect_spans`
5. `twoFlag_col_subset_spans`
6. `twoFlag_rect_coord_vanish`
7. `twoFlag_concrete_joint_stabilizer_entry_zero`
8. `twoFlag_concrete_joint_stabilizer_iff`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

open private twoFlagBasisIter_congr twoFlagBasisIter_zero twoFlagBasisIter_succ twoFlagBasisIter_lt_qf spanInd_ne_zero_iff_local
  from IPRADerivations.Algebra.FiniteFields.FiniteFieldTwoFlagCommonBasis

namespace LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles

open_ipra exports
open LeanProofs.IPRA.Algebra.FiniteFields.SubspaceSplitting
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagBruhat
open LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagCommonBasis
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
  (size subst_size entry subst_entry add mul subst_mul
   horizontal subst_horizontal vertical subst_vertical conjugate subst_conjugate
   basisChange subst_basisChange frameTest subst_frameTest
   column vertical_column
   zero_lt horizontal_lt vertical_lt mul_lt mul_horizontal_vertical
   zero_mul_matrix dot ext agree sameColumn mul_at factor_at unit_mul)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Combinatorics.FlagGridSplitting (lexIdx subst_lexIdx lexIdx_div_mod)
open LeanProofs.IPRA.Combinatorics.TwoFlagMatching (cellVal subst_cellVal)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt pair_fst pair_snd)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.PTm (subst_add subst_monus)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Private substitution, arithmetic, and column-vector helpers -/

private theorem subst_one_local {k r : ℕ} (σ : Fin k → PTm r) :
    Syn.subst σ (one : PTm k) = one := by
  simp only [one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem subst_rem_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (rem a b) = rem (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [rem, subst_ap2]

private theorem subst_quo_local {k r : ℕ} (σ : Fin k → PTm r) (a b : PTm k) :
    Syn.subst σ (quo a b) = quo (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [quo, subst_ap2]

private theorem subst_pw_local {k r : ℕ} (σ : Fin k → PTm r) (p m : PTm k) :
    Syn.subst σ (pw p m) = pw (Syn.subst σ p) (Syn.subst σ m) := by
  simp only [pw, subst_ap2]

private theorem subst_up_shift_raw {k r : ℕ} (σ : Fin k → PTm r) (t : PTm k) :
    Syn.subst (Syn.up σ) (Syn.subst (fun i : Fin k => var i.succ) t) =
      Syn.subst (fun i : Fin r => var i.succ) (Syn.subst σ t) :=
  Syn.subst_up_shift σ t

private theorem subst_inst_shift_raw {k : ℕ} (t : PTm k) (u : PTm k) :
    Syn.subst (Syn.inst t) (Syn.subst (fun i : Fin k => var i.succ) u) = u :=
  Syn.subst_inst_shift t u

private theorem fst_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT a ≐ fstT b := by
  ipra_rw [h] using [subst_fstT]

private theorem snd_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] sndT a ≐ sndT b := by
  ipra_rw [h] using [subst_sndT]

private theorem size_congr_k {p N k₁ k₂ : PTm n} (h : Γ ⊢[PRAAx] k₁ ≐ k₂) :
    Γ ⊢[PRAAx] size p N k₁ ≐ size p N k₂ := by
  ipra_rw [h] using [subst_size]

private theorem size_congr_rows {p m₁ m₂ k : PTm n} (h : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] size p m₁ k ≐ size p m₂ k := by
  ipra_rw [h] using [subst_size]

private theorem rem_congr_both {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] rem a₁ b₁ ≐ rem a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_rem_local]

private theorem quo_congr_both {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] quo a₁ b₁ ≐ quo a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_quo_local]

private theorem pw_congr_exp {p e₁ e₂ : PTm n} (h : Γ ⊢[PRAAx] e₁ ≐ e₂) :
    Γ ⊢[PRAAx] pw p e₁ ≐ pw p e₂ := by
  ipra_rw [h] using [subst_pw_local]

private theorem vertical_congr_args {p m₁ m₂ t₁ t₂ d F₁ F₂ V₁ V₂ : PTm n}
    (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (ht : Γ ⊢[PRAAx] t₁ ≐ t₂)
    (hF : Γ ⊢[PRAAx] F₁ ≐ F₂) (hV : Γ ⊢[PRAAx] V₁ ≐ V₂) :
    Γ ⊢[PRAAx] vertical p m₁ t₁ d F₁ V₁ ≐ vertical p m₂ t₂ d F₂ V₂ := by
  ipra_rw [hm, ht, hF, hV] using [subst_vertical]

private theorem entry_congr_mat {p N M₁ M₂ r c : PTm n} (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] entry p N M₁ r c ≐ entry p N M₂ r c := by
  ipra_rw [hM] using [subst_entry]

private theorem entry_congr_col {p N M r c₁ c₂ : PTm n} (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) :
    Γ ⊢[PRAAx] entry p N M r c₁ ≐ entry p N M r c₂ :=
  eqSubst1_of_eq
    (entry (Syn.shift p) (Syn.shift N) (Syn.shift M) (Syn.shift r) (Syn.shift c₁) ≐
      entry (Syn.shift p) (Syn.shift N) (Syn.shift M) (Syn.shift r) (var 0))
    (by simp only [Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    (by simp only [Fm.subst_eq, subst_entry, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift])
    hc (.eqRefl (entry p N M r c₁))

private theorem frameTest_congr_both {p t l₁ l₂ M₁ M₂ : PTm n}
    (hl : Γ ⊢[PRAAx] l₁ ≐ l₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) :
    Γ ⊢[PRAAx] frameTest p t l₁ M₁ ≐ frameTest p t l₂ M₂ := by
  ipra_rw [hl, hM] using [subst_frameTest]

private theorem spansSubspace_congr {W : PTm 2} {p N d₁ d₂ B₁ B₂ z : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hB : Γ ⊢[PRAAx] B₁ ≐ B₂)
    (h : Γ ⊢[PRAAx] spansSubspace W p N d₁ B₁ z) :
    Γ ⊢[PRAAx] spansSubspace W p N d₂ B₂ z := by
  ipra_rw [hd, hB] at h using [subst_spansSubspace]
  exact h

private theorem add_right_cancel_local {a b c : PTm n}
    (h : Γ ⊢[PRAAx] a + c ≐ b + c) : Γ ⊢[PRAAx] a ≐ b :=
  LeanProofs.IPRA.add_right_cancel h

private theorem lt_of_add_succ_le {a b c : PTm n} (h : Γ ⊢[PRAAx] le (a + succ b) c) :
    Γ ⊢[PRAAx] lt (a + b) c :=
  lt_of_lt_of_le (lt_congr (.eqRefl (a + b)) (add_succ a b).eqSymm (le_refl (succ (a + b)))) h

private theorem pos_of_lt_mul_right {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] s ≐ succ (pred s) := by
  refine .orE (zero_or_succ s) ?_ Prf.hyp0
  exact .botE _ (succ_ne_zero (le_antisymm
    (le_congr (.eqRefl (succ t)) ((congrMul (.eqRefl r) Prf.hyp0).eqTrans (mul_zero r)) h.wk)
    (zero_le _)))

private theorem quo_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (quo t s) r := by
  have hdm := div_mod_at (x := t) (pos_of_lt_mul_right h)
  exact Order.lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (le_congr (mul_comm s (quo t s)) hdm.andE₁.eqSymm
      (le_add_right (s * quo t s) (rem t s))) h)

private theorem rem_lt_of_lt_mul {t r s : PTm n} (h : Γ ⊢[PRAAx] lt t (r * s)) :
    Γ ⊢[PRAAx] lt (rem t s) s :=
  (div_mod_at (x := t) (pos_of_lt_mul_right h)).andE₂

private theorem size_vec_eq_pw (p k : PTm n) :
    Γ ⊢[PRAAx] size p k one ≐ pw p k :=
  (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.size_eq p k one).eqTrans
    (congrAp2 powF (one_mul k) (.eqRefl p))

private theorem size_zero_eq_one (p N : PTm n) :
    Γ ⊢[PRAAx] size p N zero ≐ one :=
  pw_zero (pw p N)

private theorem size_one_eq_pw (p N : PTm n) :
    Γ ⊢[PRAAx] size p N one ≐ pw p N :=
  Common.pw_one (pw p N)

private theorem pw_vec_pos (p k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt zero (pw p k) :=
  pw_one_le h1 k

private theorem pw_pos_succ (p k : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] pw p k ≐ succ (pred (pw p k)) :=
  Common.pos_of_one_le (pw_one_le h1 k)

private theorem rem_one_local (x : PTm n) : Γ ⊢[PRAAx] rem x one ≐ zero :=
  le_antisymm (Common.le_of_lt_succ (div_mod_at (x := x) (.eqRefl (succ zero))).andE₂) (zero_le _)

private theorem quo_one_local (w : PTm n) : Γ ⊢[PRAAx] quo w one ≐ w :=
  (add_zero _).eqSymm.eqTrans
    ((congrAdd (one_mul _).eqSymm (rem_one_local w).eqSymm).eqTrans
      (div_mod_at (x := w) (.eqRefl (succ zero))).andE₁.eqSymm)

private theorem digit_zero_local (m w : PTm n) :
    Γ ⊢[PRAAx] digit m w zero ≐ rem w m := by
  unfold digit
  exact rem_congr_both ((quo_congr_both (.eqRefl w) (pw_zero m)).eqTrans (quo_one_local w)) (.eqRefl m)

private theorem entry_zero_col_eq_digit (p m A i : PTm n) :
    Γ ⊢[PRAAx] entry p m A i zero ≐ digit p A i := by
  unfold LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.entry
  have hidx : Γ ⊢[PRAAx] zero * m + i ≐ i :=
    (congrAdd (zero_mul m) (.eqRefl i)).eqTrans (zero_add i)
  ipra_rw [hidx] using [subst_digit]

private theorem rem_zero_left_local {p : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem zero p ≐ zero :=
  rem_of_lt (Common.pos_of_one_le h1) h1

private theorem rem_rem_pw {p k₁ k₂ x : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hle : Γ ⊢[PRAAx] le k₁ k₂) :
    Γ ⊢[PRAAx] rem (rem x (pw p k₂)) (pw p k₁) ≐ rem x (pw p k₁) := by
  have hfac : Γ ⊢[PRAAx] pw p k₂ ≐ pw p k₁ * pw p (monus k₂ k₁) :=
    (congrAp2 powF (eq_add_of_le hle) (.eqRefl p)).eqTrans (pw_add p k₁ (monus k₂ k₁))
  exact Division.rem_rem_of_mul (Common.pos_of_one_le (pw_one_le h1 k₁))
    (Common.pos_of_one_le (pw_one_le h1 k₂)) hfac

private theorem column_zero_eq {p k x : PTm n} (h1 : Γ ⊢[PRAAx] le one p)
    (hx : Γ ⊢[PRAAx] lt x (pw p k)) :
    Γ ⊢[PRAAx] column p k x zero ≐ x := by
  unfold column
  exact (digit_zero_local (pw p k) x).eqTrans
    (rem_of_lt (pw_pos_succ p k h1) hx)

/-- For single-column vectors (`d = one`), `vertical` equals base-`p^m` packing `V * p^m + F`. -/
private theorem vertical_one_eq {p m t F V : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] lt F (pw p m)) (hV : Γ ⊢[PRAAx] lt V (pw p t)) :
    Γ ⊢[PRAAx] vertical p m t one F V ≐ V * pw p m + F := by
  have hlt : Γ ⊢[PRAAx] lt (vertical p m t one F V) (pw p (m + t)) :=
    lt_congr (.eqRefl _) (size_vec_eq_pw p (m + t)) (vertical_lt one F V h1 (.eqRefl (m + t)))
  have hcol := vertical_column (p := p) (m := m) (t := t) (N := m + t) (d := one) (j := zero)
    F V h1 (.eqRefl (m + t)) (le_refl one)
  exact (column_zero_eq h1 hlt).eqSymm.eqTrans
    (hcol.eqTrans (congrAdd (congrMul (column_zero_eq h1 hV) (.eqRefl _)) (column_zero_eq h1 hF)))

/-- Remainder modulo `p^(m + a)` splits as `rem (quo x (p^m)) (p^a) * p^m + rem x (p^m)`. -/
private theorem rem_pow_split {p m a x : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem x (pw p (m + a)) ≐ rem (quo x (pw p m)) (pw p a) * pw p m + rem x (pw p m) := by
  have hdm_m := div_mod_at (x := x) (pw_pos_succ p m h1)
  have hdm_a := div_mod_at (x := quo x (pw p m)) (pw_pos_succ p a h1)
  have hfac : Γ ⊢[PRAAx] pw p (m + a) ≐ pw p a * pw p m :=
    (pw_add p m a).eqTrans (mul_comm (pw p m) (pw p a))
  have hmul_sum : Γ ⊢[PRAAx]
      pw p m * (pw p a * quo (quo x (pw p m)) (pw p a) + rem (quo x (pw p m)) (pw p a)) ≐
      quo (quo x (pw p m)) (pw p a) * (pw p a * pw p m) + rem (quo x (pw p m)) (pw p a) * pw p m :=
    (mul_add (pw p m) _ _).eqTrans
      (congrAdd
        ((mul_comm (pw p m) _).eqTrans
          ((congrMul (mul_comm (pw p a) _) (.eqRefl (pw p m))).eqTrans (mul_assoc _ _ _)))
        (mul_comm (pw p m) _))
  have hdecomp : Γ ⊢[PRAAx] x ≐
      quo (quo x (pw p m)) (pw p a) * (pw p a * pw p m) +
      (rem (quo x (pw p m)) (pw p a) * pw p m + rem x (pw p m)) :=
    hdm_m.andE₁.eqTrans
      ((congrAdd (congrMul (.eqRefl (pw p m)) hdm_a.andE₁) (.eqRefl _)).eqTrans
        ((congrAdd hmul_sum (.eqRefl _)).eqTrans (add_assoc _ _ _)))
  have hr_lt : Γ ⊢[PRAAx]
      lt (rem (quo x (pw p m)) (pw p a) * pw p m + rem x (pw p m)) (pw p a * pw p m) :=
    lt_of_lt_of_le
      (le_congr (add_succ (rem (quo x (pw p m)) (pw p a) * pw p m) (rem x (pw p m)))
        (.eqRefl (rem (quo x (pw p m)) (pw p a) * pw p m + pw p m))
        (add_le_add_left (rem (quo x (pw p m)) (pw p a) * pw p m) hdm_m.andE₂))
      (le_congr (succ_mul (rem (quo x (pw p m)) (pw p a)) (pw p m))
        (.eqRefl (pw p a * pw p m))
        (mul_le_mul_right (pw p m) hdm_a.andE₂))
  have hprod_pos : Γ ⊢[PRAAx] pw p a * pw p m ≐ succ (pred (pw p a * pw p m)) :=
    Common.pos_of_one_le (le_congr (.eqRefl one) hfac (pw_vec_pos p (m + a) h1))
  have hstep1 := rem_congr_both hdecomp hfac
  exact hstep1.eqTrans (pair_snd hprod_pos hr_lt)

/-- Base-`p` vertical reconstruction of a prefix of length `m + a`. -/
private theorem vertical_rem_pow_split {p m a x : PTm n} (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] vertical p m a one (rem x (pw p m)) (rem (quo x (pw p m)) (pw p a)) ≐
      rem x (pw p (m + a)) := by
  have hm_lt := (div_mod_at (x := x) (pw_pos_succ p m h1)).andE₂
  have ha_lt := (div_mod_at (x := quo x (pw p m)) (pw_pos_succ p a h1)).andE₂
  exact (vertical_one_eq h1 hm_lt ha_lt).eqTrans (rem_pow_split h1).eqSymm

/-- Extract the upper slice `rem (quo W (p^m)) (p^a)` from a matching prefix `vertical p m a one F V`. -/
private theorem slice_of_prefix {p m a W F V : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] lt F (pw p m)) (hV : Γ ⊢[PRAAx] lt V (pw p a))
    (hpref : Γ ⊢[PRAAx] rem W (pw p (m + a)) ≐ vertical p m a one F V) :
    Γ ⊢[PRAAx] rem (quo W (pw p m)) (pw p a) ≐ V := by
  have hm_pos := pw_pos_succ p m h1
  have hm_lt := (div_mod_at (x := W) hm_pos).andE₂
  have h1' : Γ ⊢[PRAAx] rem (quo W (pw p m)) (pw p a) * pw p m + rem W (pw p m) ≐ V * pw p m + F :=
    (rem_pow_split (x := W) h1).eqSymm.eqTrans (hpref.eqTrans (vertical_one_eq h1 hF hV))
  exact (pair_fst hm_pos hm_lt).eqSymm.eqTrans
    ((quo_congr_both h1' (.eqRefl (pw p m))).eqTrans (pair_fst hm_pos hF))

/-- Reading entry `m + k` (`k < a`) of a packed vector `W` equals reading entry `k` of its slice. -/
private theorem entry_of_slice {p N m a k W : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hk : Γ ⊢[PRAAx] lt k a) :
    Γ ⊢[PRAAx] entry p N W (m + k) zero ≐ entry p a (rem (quo W (pw p m)) (pw p a)) k zero := by
  have hd_eq : Γ ⊢[PRAAx] digit p W (m + k) ≐ digit p (rem (quo W (pw p m)) (pw p a)) k := by
    have hq := (LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_quotient W m k h1).eqSymm
    have hp := (LeanProofs.IPRA.Foundations.RuntimePermutationWords.digit_prefix (quo W (pw p m)) h1 hk).eqSymm
    exact hq.eqTrans hp
  exact (entry_zero_col_eq_digit p N W (m + k)).eqTrans
    (hd_eq.eqTrans (entry_zero_col_eq_digit p a _ k).eqSymm)

/-- If entries `[m, m + a)` of a vector `W` vanish, the slice `rem (quo W (p^m)) (p^a)` is `zero`. -/
private theorem slice_zero_of_entries_zero {p N m a W : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift a) ⟶
      entry (Syn.shift p) (Syn.shift N) (Syn.shift W) (Syn.shift m + var 0) zero ≐ zero)) :
    Γ ⊢[PRAAx] rem (quo W (pw p m)) (pw p a) ≐ zero := by
  have hlt1 : Γ ⊢[PRAAx] lt (rem (quo W (pw p m)) (pw p a)) (size p a one) :=
    lt_congr (.eqRefl _) (size_vec_eq_pw p a).eqSymm
      (div_mod_at (x := quo W (pw p m)) (pw_pos_succ p a h1)).andE₂
  refine ext h1 hlt1 (zero_lt a one h1) ?_
  unfold agree sameColumn
  ipra_enter [hj, hk] with [h1, hz] using [subst_entry, subst_rem_local, subst_quo_local, subst_pw_local]
  let p'' := Syn.shift (Syn.shift p)
  let N'' := Syn.shift (Syn.shift N)
  let m'' := Syn.shift (Syn.shift m)
  let a'' := Syn.shift (Syn.shift a)
  let W'' := Syn.shift (Syn.shift W)
  let Δ := lt (var 0) a'' :: lt (var 1) one :: List.map (Fm.shift ∘ Fm.shift) Γ
  have hj0 : Δ ⊢[PRAAx] var 1 ≐ zero := le_antisymm (Common.le_of_lt_succ hj) (zero_le _)
  have hq := Prf.allE (var 0) hz
  simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, subst_add,
    Syn.subst_var, Syn.inst_zero, subst_up_shift_raw, subst_inst_shift_raw,
    ConciseIPRA.PTm.subst_zero] at hq
  have hz_k : Δ ⊢[PRAAx] entry p'' N'' W'' (m'' + var 0) zero ≐ zero := hq.impE hk
  have hz_rhs : Δ ⊢[PRAAx] entry p'' a'' zero (var 0) zero ≐ zero := by
    have hall := (col_eq_zero_iff (p := p'') (N := a'') (v := zero) h1 (zero_lt a'' one h1)).mp (.eqRefl zero)
    have hqa := Prf.allE (var 0) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, Syn.subst_var,
      Syn.inst_zero, ConciseIPRA.PTm.subst_zero] at hqa
    have hqa' : Δ ⊢[PRAAx] lt (var 0) a'' ⟶ entry p'' a'' zero (var 0) zero ≐ zero := by
      have heq_s (x : PTm (n + 1 + 1)) : Syn.subst (Syn.inst (var 0)) (Syn.shift x) = x :=
        subst_inst_shift_raw (var 0) x
      have htmp := hqa
      simp only [heq_s] at htmp
      exact htmp
    exact hqa'.impE hk
  exact (entry_congr_col hj0).eqTrans
    ((entry_of_slice h1 hk).eqSymm.eqTrans
      (hz_k.eqTrans (hz_rhs.eqSymm.eqTrans (entry_congr_col hj0).eqSymm)))

/-! ## Section 1 — Boolean selector, rectangle indicator, and `selectRectIter` -/

/-- Branchless selector: equals `x` when `b = 1` and `y` when `b = 0`. -/
def sel (b x y : PTm n) : PTm n := b * x + monus one b * y

ipra_subst sel [PTm.subst_mul, subst_add, subst_monus, subst_one_local]

private theorem sel_one (x y : PTm n) : Γ ⊢[PRAAx] sel one x y ≐ x := by
  unfold sel
  exact (congrAdd (one_mul x) ((congrMul (monus_self one) (.eqRefl y)).eqTrans (zero_mul y))).eqTrans (add_zero x)

private theorem sel_zero (x y : PTm n) : Γ ⊢[PRAAx] sel zero x y ≐ y := by
  unfold sel
  exact (congrAdd (zero_mul x) ((congrMul (monus_zero one) (.eqRefl y)).eqTrans (one_mul y))).eqTrans (zero_add y)

private theorem sel_congr_cond {b₁ b₂ x y : PTm n} (h : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] sel b₁ x y ≐ sel b₂ x y := by
  ipra_rw [h] using [subst_sel]

/-- Boolean indicator of the rectangle `[0, a) × [0, b)`: equals `1` iff `i < a ∧ j < b`. -/
def inRect (a b i j : PTm n) : PTm n :=
  eqb (monus (succ i) a + monus (succ j) b) zero

ipra_subst inRect [subst_eqb, subst_add, subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem inRect_of_lt {a b i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i a) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] inRect a b i j ≐ one :=
  eqb_of_eq ((congrAdd hi hj).eqTrans (add_zero zero))

private theorem inRect_of_ge {a b i j : PTm n}
    (h : Γ ⊢[PRAAx] le a i ⋎ le b j) :
    Γ ⊢[PRAAx] inRect a b i j ≐ zero := by
  refine eqb_of_ne (.impI ?_)
  have hz1 : ((monus (succ i) a + monus (succ j) b ≐ zero) :: Γ) ⊢[PRAAx]
      monus (succ i) a ≐ zero :=
    le_antisymm (le_trans (le_add_right _ _) (le_congr (.eqRefl _) Prf.hyp0 (le_refl _))) (zero_le _)
  have hz2 : ((monus (succ i) a + monus (succ j) b ≐ zero) :: Γ) ⊢[PRAAx]
      monus (succ j) b ≐ zero :=
    le_antisymm (le_trans (le_add_left _ _) (le_congr (.eqRefl _) Prf.hyp0 (le_refl _))) (zero_le _)
  exact .orE h.wk (lt_irrefl i _ (lt_of_lt_of_le hz1.wk Prf.hyp0))
    (lt_irrefl j _ (lt_of_lt_of_le hz2.wk Prf.hyp0))

private theorem inRect_cases (a b i j : PTm n) :
    Γ ⊢[PRAAx] (lt i a ⋏ lt j b ⋏ (inRect a b i j ≐ one)) ⋎
      ((le a i ⋎ le b j) ⋏ (inRect a b i j ≐ zero)) := by
  ipra_cases (lt_or_le i a) as [hi, hia]
  · ipra_cases (lt_or_le j b) as [hj, hjb] with [hi]
    · exact .orI₁ (.andI hi (.andI hj (inRect_of_lt hi hj)))
    · exact .orI₂ (.andI (.orI₂ hjb) (inRect_of_ge (.orI₂ hjb)))
  · exact .orI₂ (.andI (.orI₁ hia) (inRect_of_ge (.orI₁ hia)))

private def selectRectStep (F G : PTm 2) : PTm 3 :=
  let param := var 2
  let p := fstT param
  let N := fstT (sndT param)
  let s := fstT (sndT (sndT param))
  let zF := fstT (sndT (sndT (sndT param)))
  let zG := fstT (sndT (sndT (sndT (sndT param))))
  let a := fstT (sndT (sndT (sndT (sndT (sndT param)))))
  let b := sndT (sndT (sndT (sndT (sndT (sndT param)))))
  let t := var 0
  let acc := var 1
  let d := fstT acc
  let M := sndT acc
  let i := quo t s
  let j := rem t s
  let w := cellWidth F G p N zF zG i j
  let V := cellFrame F G p N zF zG i j
  sel (inRect a b i j) (pairT (d + w) (horizontal p N d M V)) acc

/-- Cumulative rectangular sub-frame state `⟨d_sel(t), M_sel(t)⟩` collecting cells in `[0, a) × [0, b)`
among `0, …, t - 1`. -/
def selectRectIter (F G : PTm 2) (p N s zF zG a b t : PTm n) : PTm n :=
  ap2 (rec2 (pairT zero zero) (selectRectStep F G)) t
    (pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a b))))))

ipra_subst selectRectIter

/-- Final rectangular sub-frame pair `⟨width, frame⟩` for `[0, a) × [0, b)`. -/
def selectRect (F G : PTm 2) (p N r s zF zG a b : PTm n) : PTm n :=
  selectRectIter F G p N s zF zG a b (r * s)

ipra_subst selectRect [subst_selectRectIter, PTm.subst_mul]

/-- Column count of the selected rectangle `[0, a) × [0, b)`. -/
def rectWidth (F G : PTm 2) (p N r s zF zG a b : PTm n) : PTm n :=
  fstT (selectRect F G p N r s zF zG a b)

ipra_subst rectWidth [subst_selectRect, subst_fstT]

/-- Packed frame matrix of the selected rectangle `[0, a) × [0, b)`. -/
def rectFrame (F G : PTm 2) (p N r s zF zG a b : PTm n) : PTm n :=
  sndT (selectRect F G p N r s zF zG a b)

ipra_subst rectFrame [subst_selectRect, subst_sndT]

private theorem selectRectIter_congr {F G : PTm 2} {p N s zF zG a b t₁ t₂ : PTm n}
    (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] selectRectIter F G p N s zF zG a b t₁ ≐ selectRectIter F G p N s zF zG a b t₂ := by
  ipra_rw [h] using [subst_selectRectIter]

private theorem selectRectIter_zero (F G : PTm 2) (p N s zF zG a b : PTm n) :
    Γ ⊢[PRAAx] selectRectIter F G p N s zF zG a b zero ≐ pairT zero zero := by
  unfold selectRectIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [subst_pairT, ConciseIPRA.PTm.subst_zero]
  exact .eqRefl _

private theorem pw_congr_both {p₁ p₂ e₁ e₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (he : Γ ⊢[PRAAx] e₁ ≐ e₂) :
    Γ ⊢[PRAAx] pw p₁ e₁ ≐ pw p₂ e₂ :=
  congrAp2 powF he hp

private theorem pairT_congr {a₁ a₂ b₁ b₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] pairT a₁ b₁ ≐ pairT a₂ b₂ := by
  ipra_rw [ha, hb] using [subst_pairT]

private theorem sel_congr {c₁ c₂ x₁ x₂ y₁ y₂ : PTm n}
    (hc : Γ ⊢[PRAAx] c₁ ≐ c₂) (hx : Γ ⊢[PRAAx] x₁ ≐ x₂) (hy : Γ ⊢[PRAAx] y₁ ≐ y₂) :
    Γ ⊢[PRAAx] sel c₁ x₁ y₁ ≐ sel c₂ x₂ y₂ := by
  ipra_rw [hc, hx, hy] using [subst_sel]

private theorem inRect_congr {a₁ a₂ b₁ b₂ i₁ i₂ j₁ j₂ : PTm n}
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂)
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] inRect a₁ b₁ i₁ j₁ ≐ inRect a₂ b₂ i₂ j₂ :=
  (by ipra_rw [ha, hb] using [subst_inRect] : Γ ⊢[PRAAx] inRect a₁ b₁ i₁ j₁ ≐ inRect a₂ b₂ i₁ j₁).eqTrans
    (by ipra_rw [hi, hj] using [subst_inRect])

private theorem horizontal_congr {p₁ p₂ N₁ N₂ d₁ d₂ M₁ M₂ V₁ V₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂) (hV : Γ ⊢[PRAAx] V₁ ≐ V₂) :
    Γ ⊢[PRAAx] horizontal p₁ N₁ d₁ M₁ V₁ ≐ horizontal p₂ N₂ d₂ M₂ V₂ :=
  (by ipra_rw [hp, hN] using [subst_horizontal] :
    Γ ⊢[PRAAx] horizontal p₁ N₁ d₁ M₁ V₁ ≐ horizontal p₂ N₂ d₁ M₁ V₁).eqTrans
    (by ipra_rw [hd, hM, hV] using [subst_horizontal])

private theorem vertical_congr_all {p₁ p₂ m₁ m₂ t₁ t₂ d F₁ F₂ V₁ V₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) (ht : Γ ⊢[PRAAx] t₁ ≐ t₂)
    (hF : Γ ⊢[PRAAx] F₁ ≐ F₂) (hV : Γ ⊢[PRAAx] V₁ ≐ V₂) :
    Γ ⊢[PRAAx] vertical p₁ m₁ t₁ d F₁ V₁ ≐ vertical p₂ m₂ t₂ d F₂ V₂ :=
  (by ipra_rw [hp, hm, ht] using [subst_vertical] :
    Γ ⊢[PRAAx] vertical p₁ m₁ t₁ d F₁ V₁ ≐ vertical p₂ m₂ t₂ d F₁ V₁).eqTrans
    (by ipra_rw [hF, hV] using [subst_vertical])

private theorem mul_congr_lAB {p m l₁ l₂ k A₁ A₂ B₁ B₂ : PTm n}
    (hl : Γ ⊢[PRAAx] l₁ ≐ l₂) (hA : Γ ⊢[PRAAx] A₁ ≐ A₂) (hB : Γ ⊢[PRAAx] B₁ ≐ B₂) :
    Γ ⊢[PRAAx] mul p m l₁ k A₁ B₁ ≐ mul p m l₂ k A₂ B₂ := by
  ipra_rw [hl, hA, hB] using [subst_mul]

private theorem colsInSubspace_congr {W : PTm 2} {p N d₁ d₂ M₁ M₂ z : PTm n}
    (hd : Γ ⊢[PRAAx] d₁ ≐ d₂) (hM : Γ ⊢[PRAAx] M₁ ≐ M₂)
    (h : Γ ⊢[PRAAx] colsInSubspace W p N d₁ M₁ z) :
    Γ ⊢[PRAAx] colsInSubspace W p N d₂ M₂ z := by
  ipra_rw [hd, hM] at h using [subst_colsInSubspace]
  exact h

private theorem cellWidth_congr {F G : PTm 2} {p₁ p₂ N₁ N₂ zF₁ zF₂ zG₁ zG₂ i₁ i₂ j₁ j₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hzF : Γ ⊢[PRAAx] zF₁ ≐ zF₂) (hzG : Γ ⊢[PRAAx] zG₁ ≐ zG₂)
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] cellWidth F G p₁ N₁ zF₁ zG₁ i₁ j₁ ≐ cellWidth F G p₂ N₂ zF₂ zG₂ i₂ j₂ :=
  (by ipra_rw [hp, hN] using [subst_cellWidth] :
    Γ ⊢[PRAAx] cellWidth F G p₁ N₁ zF₁ zG₁ i₁ j₁ ≐ cellWidth F G p₂ N₂ zF₁ zG₁ i₁ j₁).eqTrans
    ((by ipra_rw [hzF, hzG] using [subst_cellWidth] :
      Γ ⊢[PRAAx] cellWidth F G p₂ N₂ zF₁ zG₁ i₁ j₁ ≐ cellWidth F G p₂ N₂ zF₂ zG₂ i₁ j₁).eqTrans
      (by ipra_rw [hi, hj] using [subst_cellWidth]))

private theorem cellFrame_congr {F G : PTm 2} {p₁ p₂ N₁ N₂ zF₁ zF₂ zG₁ zG₂ i₁ i₂ j₁ j₂ : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂)
    (hzF : Γ ⊢[PRAAx] zF₁ ≐ zF₂) (hzG : Γ ⊢[PRAAx] zG₁ ≐ zG₂)
    (hi : Γ ⊢[PRAAx] i₁ ≐ i₂) (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] cellFrame F G p₁ N₁ zF₁ zG₁ i₁ j₁ ≐ cellFrame F G p₂ N₂ zF₂ zG₂ i₂ j₂ :=
  (by ipra_rw [hp, hN] using [subst_cellFrame] :
    Γ ⊢[PRAAx] cellFrame F G p₁ N₁ zF₁ zG₁ i₁ j₁ ≐ cellFrame F G p₂ N₂ zF₁ zG₁ i₁ j₁).eqTrans
    ((by ipra_rw [hzF, hzG] using [subst_cellFrame] :
      Γ ⊢[PRAAx] cellFrame F G p₂ N₂ zF₁ zG₁ i₁ j₁ ≐ cellFrame F G p₂ N₂ zF₂ zG₂ i₁ j₁).eqTrans
      (by ipra_rw [hi, hj] using [subst_cellFrame]))

private theorem twoFlagBasisIter_congr_all {F G : PTm 2} {p₁ p₂ N₁ N₂ s₁ s₂ zF₁ zF₂ zG₁ zG₂ t : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (hs : Γ ⊢[PRAAx] s₁ ≐ s₂)
    (hzF : Γ ⊢[PRAAx] zF₁ ≐ zF₂) (hzG : Γ ⊢[PRAAx] zG₁ ≐ zG₂) :
    Γ ⊢[PRAAx] twoFlagBasisIter F G p₁ N₁ s₁ zF₁ zG₁ t ≐ twoFlagBasisIter F G p₂ N₂ s₂ zF₂ zG₂ t :=
  (by ipra_rw [hp, hN, hs] using [subst_twoFlagBasisIter] :
    Γ ⊢[PRAAx] twoFlagBasisIter F G p₁ N₁ s₁ zF₁ zG₁ t ≐ twoFlagBasisIter F G p₂ N₂ s₂ zF₁ zG₁ t).eqTrans
    (by ipra_rw [hzF, hzG] using [subst_twoFlagBasisIter])

private theorem selectRectIter_congr_all {F G : PTm 2} {p₁ p₂ N₁ N₂ s₁ s₂ zF₁ zF₂ zG₁ zG₂ a₁ a₂ b₁ b₂ t : PTm n}
    (hp : Γ ⊢[PRAAx] p₁ ≐ p₂) (hN : Γ ⊢[PRAAx] N₁ ≐ N₂) (hs : Γ ⊢[PRAAx] s₁ ≐ s₂)
    (hzF : Γ ⊢[PRAAx] zF₁ ≐ zF₂) (hzG : Γ ⊢[PRAAx] zG₁ ≐ zG₂)
    (ha : Γ ⊢[PRAAx] a₁ ≐ a₂) (hb : Γ ⊢[PRAAx] b₁ ≐ b₂) :
    Γ ⊢[PRAAx] selectRectIter F G p₁ N₁ s₁ zF₁ zG₁ a₁ b₁ t ≐ selectRectIter F G p₂ N₂ s₂ zF₂ zG₂ a₂ b₂ t :=
  (by ipra_rw [hp, hN, hs] using [subst_selectRectIter] :
    Γ ⊢[PRAAx] selectRectIter F G p₁ N₁ s₁ zF₁ zG₁ a₁ b₁ t ≐ selectRectIter F G p₂ N₂ s₂ zF₁ zG₁ a₁ b₁ t).eqTrans
    ((by ipra_rw [hzF, hzG] using [subst_selectRectIter] :
      Γ ⊢[PRAAx] selectRectIter F G p₂ N₂ s₂ zF₁ zG₁ a₁ b₁ t ≐ selectRectIter F G p₂ N₂ s₂ zF₂ zG₂ a₁ b₁ t).eqTrans
      (by ipra_rw [ha, hb] using [subst_selectRectIter]))

private theorem selectRectIter_succ (F G : PTm 2) (p N s zF zG a b t : PTm n) :
    let acc := selectRectIter F G p N s zF zG a b t
    let d := fstT acc
    let M := sndT acc
    let i := quo t s
    let j := rem t s
    let w := cellWidth F G p N zF zG i j
    let V := cellFrame F G p N zF zG i j
    Γ ⊢[PRAAx] selectRectIter F G p N s zF zG a b (succ t) ≐
      sel (inRect a b i j) (pairT (d + w) (horizontal p N d M V)) acc := by
  unfold selectRectIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [selectRectStep, subst_sel, subst_inRect, subst_pairT, subst_add, subst_horizontal,
    subst_cellWidth, subst_cellFrame, subst_fstT, subst_sndT,
    subst_quo_local, subst_rem_local, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let param := pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a b)))))
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT param ≐ pairT N (pairT s (pairT zF (pairT zG (pairT a b)))) := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT param) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT s (pairT zF (pairT zG (pairT a b))) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ s := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ pairT zF (pairT zG (pairT a b)) := (snd_congr h2).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT param))) ≐ zF := (fst_congr h3).eqTrans (fst_pair _ _)
  have h4 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT param))) ≐ pairT zG (pairT a b) := (snd_congr h3).eqTrans (snd_pair _ _)
  have hzG : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT param)))) ≐ zG := (fst_congr h4).eqTrans (fst_pair _ _)
  have h5 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT param)))) ≐ pairT a b := (snd_congr h4).eqTrans (snd_pair _ _)
  have ha : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT (sndT param))))) ≐ a := (fst_congr h5).eqTrans (fst_pair _ _)
  have hb : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT (sndT param))))) ≐ b := (snd_congr h5).eqTrans (snd_pair _ _)
  have hi := quo_congr_both (.eqRefl t) hs
  have hj := rem_congr_both (.eqRefl t) hs
  have hcond := inRect_congr ha hb hi hj
  have hw := cellWidth_congr (F := F) (G := G) hp hN hzF hzG hi hj
  have hV := cellFrame_congr (F := F) (G := G) hp hN hzF hzG hi hj
  exact sel_congr hcond
    (pairT_congr (congrAdd (.eqRefl _) hw) (horizontal_congr hp hN (.eqRefl _) (.eqRefl _) hV))
    (.eqRefl _)

private theorem selectRectIter_succ_in {F G : PTm 2} {p N s zF zG a b t : PTm n}
    (hi : Γ ⊢[PRAAx] lt (quo t s) a) (hj : Γ ⊢[PRAAx] lt (rem t s) b) :
    let acc := selectRectIter F G p N s zF zG a b t
    Γ ⊢[PRAAx] selectRectIter F G p N s zF zG a b (succ t) ≐
      pairT (fstT acc + cellWidth F G p N zF zG (quo t s) (rem t s))
        (horizontal p N (fstT acc) (sndT acc) (cellFrame F G p N zF zG (quo t s) (rem t s))) :=
  (selectRectIter_succ F G p N s zF zG a b t).eqTrans
    ((sel_congr_cond (inRect_of_lt hi hj)).eqTrans (sel_one _ _))

private theorem selectRectIter_succ_out {F G : PTm 2} {p N s zF zG a b t : PTm n}
    (h : Γ ⊢[PRAAx] le a (quo t s) ⋎ le b (rem t s)) :
    Γ ⊢[PRAAx] selectRectIter F G p N s zF zG a b (succ t) ≐
      selectRectIter F G p N s zF zG a b t :=
  (selectRectIter_succ F G p N s zF zG a b t).eqTrans
    ((sel_congr_cond (inRect_of_ge h)).eqTrans (sel_zero _ _))

private theorem selectRectIter_lt {F G : PTm 2} {p N r s zF zG a b t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (ht : Γ ⊢[PRAAx] le t (r * s)) :
    Γ ⊢[PRAAx] lt (sndT (selectRectIter F G p N s zF zG a b t))
      (size p N (fstT (selectRectIter F G p N s zF zG a b t))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall : ∀ (t₀ : PTm n), Γ ⊢[PRAAx] le t₀ (r * s) ⟶
      lt (sndT (selectRectIter F G p N s zF zG a b t₀))
        (size p N (fstT (selectRectIter F G p N s zF zG a b t₀))) := fun t₀ => by
    ipra_induct t₀ using [subst_le, subst_selectRectIter, subst_fstT, subst_sndT, subst_size]
    · refine .impI ?_
      have hs0 := selectRectIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
      exact lt_congr ((snd_congr hs0).eqTrans (snd_pair zero zero)).eqSymm
        (size_congr_k ((fst_congr hs0).eqTrans (fst_pair zero zero)).eqSymm)
        (zero_lt N zero h1.wk)
    · ipra_step [ih] with [hp, hF, hG]
        using [subst_le, subst_selectRectIter, subst_fstT, subst_sndT, subst_size]
      let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
      let t' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ t') (r' * s') ::
        (le t' (r' * s') ⟶
          lt (sndT (selectRectIter F G p' N' s' zF' zG' a' b' t'))
            (size p' N' (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t')))) ::
        List.map Fm.shift Γ
      have ht_lt : Δ ⊢[PRAAx] lt t' (r' * s') := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt ht_lt)
      ipra_cases (inRect_cases a' b' (quo t' s') (rem t' s')) as [hin, hout] with [hp.wk, hF.wk, hG.wk, ht_lt, hprev]
      · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p') (N := N') (s := s')
          (zF := zF') (zG := zG') (a := a') (b := b') (t := t') hin.andE₁ hin.andE₂.andE₁
        have hcell := twoFlag_cell_spec hp.wk hF.wk hG.wk (quo_lt_of_lt_mul ht_lt) (rem_lt_of_lt_mul ht_lt)
        exact lt_congr ((snd_congr hst).eqTrans (snd_pair _ _)).eqSymm
          (size_congr_k ((fst_congr hst).eqTrans (fst_pair _ _)).eqSymm)
          (horizontal_lt (.eqRefl _) hprev hcell.andE₁)
      · have hst := selectRectIter_succ_out (F := F) (G := G) (p := p') (N := N') (s := s')
          (zF := zF') (zG := zG') (a := a') (b := b') (t := t') hout.andE₁
        exact lt_congr (snd_congr hst).eqSymm (size_congr_k (fst_congr hst).eqSymm) hprev
  exact (hall t).impE ht

private theorem selectRectIter_width_le_basis {F G : PTm 2} {p N r s zF zG a b t : PTm n}
    (ht : Γ ⊢[PRAAx] le t (r * s)) :
    Γ ⊢[PRAAx] le (fstT (selectRectIter F G p N s zF zG a b t))
      (fstT (twoFlagBasisIter F G p N s zF zG t)) := by
  have hall : ∀ (t₀ : PTm n), Γ ⊢[PRAAx] le t₀ (r * s) ⟶
      le (fstT (selectRectIter F G p N s zF zG a b t₀))
        (fstT (twoFlagBasisIter F G p N s zF zG t₀)) := fun t₀ => by
    ipra_induct t₀ using [subst_le, subst_selectRectIter, subst_twoFlagBasisIter, subst_fstT]
    · refine .impI ?_
      have hs0 := selectRectIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
      have hb0 := twoFlagBasisIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG
      exact le_congr ((fst_congr hs0).eqTrans (fst_pair zero zero)).eqSymm
        ((fst_congr hb0).eqTrans (fst_pair zero zero)).eqSymm (le_refl zero)
    · ipra_step [ih] using [subst_le, subst_selectRectIter, subst_twoFlagBasisIter, subst_fstT]
      let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
      let t' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ t') (r' * s') ::
        (le t' (r' * s') ⟶
          le (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t'))
            (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t'))) ::
        List.map Fm.shift Γ
      have ht_lt : Δ ⊢[PRAAx] lt t' (r' * s') := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt ht_lt)
      have hb_st := (fst_congr (twoFlagBasisIter_succ (Γ := Δ) F G p' N' s' zF' zG' t')).eqTrans (fst_pair _ _)
      ipra_cases (inRect_cases a' b' (quo t' s') (rem t' s')) as [hin, hout] with [hprev, hb_st]
      · have hs_st := (fst_congr (selectRectIter_succ_in (F := F) (G := G) (p := p') (N := N') (s := s')
          (zF := zF') (zG := zG') (a := a') (b := b') (t := t') hin.andE₁ hin.andE₂.andE₁)).eqTrans (fst_pair _ _)
        exact le_congr hs_st.eqSymm hb_st.eqSymm (add_le_add_right _ hprev)
      · have hs_st := fst_congr (selectRectIter_succ_out (F := F) (G := G) (p := p') (N := N') (s := s')
          (zF := zF') (zG := zG') (a := a') (b := b') (t := t') hout.andE₁)
        exact le_congr hs_st.eqSymm hb_st.eqSymm (le_trans hprev (le_add_right _ _))
  exact (hall t).impE ht

private theorem selectRectIter_width_const_row_tail {F G : PTm 2} {p N s zF zG a b i : PTm n}
    (hb : Γ ⊢[PRAAx] le b s) :
    Γ ⊢[PRAAx] fstT (selectRectIter F G p N s zF zG a b (succ i * s)) ≐
      fstT (selectRectIter F G p N s zF zG a b (lexIdx s i b)) := by
  have hall : ∀ (k : PTm n), Γ ⊢[PRAAx] le (b + k) s ⟶
      fstT (selectRectIter F G p N s zF zG a b (lexIdx s i (b + k))) ≐
      fstT (selectRectIter F G p N s zF zG a b (lexIdx s i b)) := fun k => by
    ipra_induct k using [subst_le, subst_add, subst_selectRectIter, subst_fstT, subst_lexIdx]
    · refine .impI ?_
      exact fst_congr (selectRectIter_congr (congrAdd (.eqRefl (i * s)) (add_zero b)))
    · ipra_step [ih] using [subst_le, subst_add, subst_selectRectIter, subst_fstT, subst_lexIdx]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b; let i' := Syn.shift i
      let k' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (b' + succ k') s' ::
        (le (b' + k') s' ⟶
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' (b' + k'))) ≐
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' b'))) ::
        List.map Fm.shift Γ
      have hle : Δ ⊢[PRAAx] le (b' + succ k') s' := Prf.hyp0
      have hj_lt := lt_of_add_succ_le hle
      have hprev := ih.wk.impE (le_of_lt hj_lt)
      have hdm := lexIdx_div_mod (c := s') (i := i') (j := b' + k') hj_lt
      have hge : Δ ⊢[PRAAx] le a' (quo (lexIdx s' i' (b' + k')) s') ⋎
          le b' (rem (lexIdx s' i' (b' + k')) s') :=
        .orI₂ (le_congr (.eqRefl b') hdm.andE₂.eqSymm (le_add_right b' k'))
      have hst := (selectRectIter_congr (F := F) (G := G) (p := p') (N := N') (s := s')
        (zF := zF') (zG := zG') (a := a') (b := b')
        ((congrAdd (.eqRefl (i' * s')) (add_succ b' k')).eqTrans (add_succ (i' * s') (b' + k')))).eqTrans
        (selectRectIter_succ_out hge)
      exact (fst_congr hst).eqTrans hprev
  have h1 := (hall (monus s b)).impE (le_congr (eq_add_of_le hb) (.eqRefl s) (le_refl s))
  have hmul : Γ ⊢[PRAAx] succ i * s ≐ lexIdx s i (b + monus s b) := by
    unfold lexIdx
    exact (succ_mul i s).eqTrans
      (congrAdd (.eqRefl (i * s)) (eq_add_of_le hb))
  exact (fst_congr (selectRectIter_congr hmul)).eqTrans h1

private theorem selectRectIter_width_const_skip_row {F G : PTm 2} {p N s zF zG a b i : PTm n}
    (ha_i : Γ ⊢[PRAAx] le a i) :
    Γ ⊢[PRAAx] fstT (selectRectIter F G p N s zF zG a b (succ i * s)) ≐
      fstT (selectRectIter F G p N s zF zG a b (i * s)) := by
  have hall : ∀ (j : PTm n), Γ ⊢[PRAAx] le j s ⟶
      fstT (selectRectIter F G p N s zF zG a b (lexIdx s i j)) ≐
      fstT (selectRectIter F G p N s zF zG a b (i * s)) := fun j => by
    ipra_induct j using [subst_le, subst_selectRectIter, subst_fstT, subst_lexIdx]
    · refine .impI ?_
      exact fst_congr (selectRectIter_congr (add_zero (i * s)))
    · ipra_step [ih] with [ha_i] using [subst_le, subst_selectRectIter, subst_fstT, subst_lexIdx]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b; let i' := Syn.shift i
      let j' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ j') s' ::
        (le j' s' ⟶
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' j')) ≐
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (i' * s'))) ::
        List.map Fm.shift Γ
      have hj_lt : Δ ⊢[PRAAx] lt j' s' := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt hj_lt)
      have hdm := lexIdx_div_mod (c := s') (i := i') (j := j') hj_lt
      have hge : Δ ⊢[PRAAx] le a' (quo (lexIdx s' i' j') s') ⋎
          le b' (rem (lexIdx s' i' j') s') :=
        .orI₁ (le_congr (.eqRefl a') hdm.andE₁.eqSymm ha_i.wk)
      have hst := (selectRectIter_congr (F := F) (G := G) (p := p') (N := N') (s := s')
        (zF := zF') (zG := zG') (a := a') (b := b') (add_succ (i' * s') j')).eqTrans
        (selectRectIter_succ_out hge)
      exact (fst_congr hst).eqTrans hprev
  have h1 := (hall s).impE (le_refl s)
  have hmul : Γ ⊢[PRAAx] succ i * s ≐ lexIdx s i s := succ_mul i s
  exact (fst_congr (selectRectIter_congr hmul)).eqTrans h1

private theorem selectRect_row_step {F G : PTm 2} {p N r s zF zG a b i : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) (hi_a : Γ ⊢[PRAAx] lt i a)
    (hrow0 : Γ ⊢[PRAAx] fstT (selectRectIter F G p N s zF zG a b (i * s)) ≐
      subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT b zG))) :
    Γ ⊢[PRAAx] fstT (selectRectIter F G p N s zF zG a b (succ i * s)) ≐
      subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT b zG)) := by
  have hi_r := lt_of_lt_of_le hi_a ha
  have hall : ∀ (j₀ : PTm n), Γ ⊢[PRAAx] le j₀ b ⟶
      fstT (selectRectIter F G p N s zF zG a b (lexIdx s i j₀)) +
        subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT j₀ zG)) ≐
      subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT b zG)) +
        subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT j₀ zG)) := fun j₀ => by
    ipra_induct j₀ using [subst_le, subst_add, subst_selectRectIter, subst_fstT, subst_lexIdx,
      subst_subspaceDim, subst_pairT]
    · refine .impI ?_
      have hzt := twoFlag_gridZeroTop hp hF hG
      have hD00 : Γ ⊢[PRAAx] subspaceDim (interInd F G) p N (pairT (pairT i zF) (pairT zero zG)) ≐ zero := by
        have hq := Prf.allE i hzt
        simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
        exact (twoFlagDimTable_at F G p N zF zG i zero).eqSymm.eqTrans (hq.impE (le_of_lt hi_r))
      have hD10 : Γ ⊢[PRAAx] subspaceDim (interInd F G) p N (pairT (pairT (succ i) zF) (pairT zero zG)) ≐ zero := by
        have hq := Prf.allE (succ i) hzt
        simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
          ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
        exact (twoFlagDimTable_at F G p N zF zG (succ i) zero).eqSymm.eqTrans (hq.impE hi_r)
      have hiter0 := fst_congr (selectRectIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N)
        (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (add_zero (i * s)))
      exact ((congrAdd hiter0 hD00).eqTrans
        ((add_zero _).eqTrans (hrow0.eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) hD10.eqSymm))))).wk
    · ipra_step [ih] with [hp, hF, hG, hb, hi_a, hi_r]
        using [subst_le, subst_add, subst_selectRectIter, subst_fstT, subst_lexIdx,
          subst_subspaceDim, subst_pairT]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b; let i' := Syn.shift i
      let j' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ j') b' ::
        (le j' b' ⟶
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' j')) +
            subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT j' zG')) ≐
          subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT b' zG')) +
            subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT j' zG'))) ::
        List.map Fm.shift Γ
      have hj_b : Δ ⊢[PRAAx] lt j' b' := Prf.hyp0
      have hj_s := lt_of_lt_of_le hj_b hb.wk
      have hprev := ih.wk.impE (le_of_lt hj_b)
      have hdm := lexIdx_div_mod (c := s') (i := i') (j := j') hj_s
      have hcell := twoFlag_cell_spec hp.wk hF.wk hG.wk hi_r.wk hj_s
      have hst := (selectRectIter_congr (F := F) (G := G) (p := p') (N := N') (s := s')
        (zF := zF') (zG := zG') (a := a') (b := b') (add_succ (i' * s') j')).eqTrans
        (selectRectIter_succ_in (lt_congr hdm.andE₁.eqSymm (.eqRefl _) hi_a.wk)
          (lt_congr hdm.andE₂.eqSymm (.eqRefl _) hj_b))
      let d := fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' j'))
      let w := cellWidth F G p' N' zF' zG' i' j'
      have hd_eq : Δ ⊢[PRAAx] fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' (succ j'))) ≐ d + w := by
        have h1 : Δ ⊢[PRAAx] fstT (selectRectIter F G p' N' s' zF' zG' a' b' (lexIdx s' i' (succ j'))) ≐
            d + cellWidth F G p' N' zF' zG' (quo (lexIdx s' i' j') s') (rem (lexIdx s' i' j') s') :=
          (fst_congr hst).eqTrans (fst_pair _ _)
        have h2 : Δ ⊢[PRAAx] d + cellWidth F G p' N' zF' zG' (quo (lexIdx s' i' j') s') (rem (lexIdx s' i' j') s') ≐ d + w := by
          ipra_rw [hdm.andE₁, hdm.andE₂] using [subst_add, subst_cellWidth]
        exact h1.eqTrans h2
      have hcancel : Δ ⊢[PRAAx] (d + w) +
            subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT (succ j') zG')) ≐
          subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT b' zG')) +
            subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT (succ j') zG')) := by
        refine add_right_cancel_local (c := subspaceDim (interInd F G) p' N' (pairT (pairT (succ i') zF') (pairT j' zG'))) ?_
        have hL := (congrAdd (add_assoc d w _) (.eqRefl _)).eqTrans
          ((add_assoc d (w + _) _).eqTrans
            ((congrAdd (.eqRefl d) hcell.andE₂.andE₂.andE₂.andE₁).eqTrans
              ((congrAdd (.eqRefl d) (add_comm _ _)).eqTrans
                ((add_assoc d _ _).eqSymm.eqTrans (congrAdd hprev (.eqRefl _))))))
        exact hL.eqTrans ((add_assoc _ _ _).eqTrans
          ((congrAdd (.eqRefl _) (add_comm _ _)).eqTrans (add_assoc _ _ _).eqSymm))
      exact (congrAdd hd_eq (.eqRefl _)).eqTrans hcancel
  have hb_eq := add_right_cancel_local (((hall b).impE (le_refl b)).eqTrans (add_comm _ _))
  exact (selectRectIter_width_const_row_tail hb).eqTrans hb_eq

/-- Exact column count of `selectRect`: `rectWidth ... a b = dim(F_a ∩ G_b)`. -/
theorem selectRect_width_eq {F G : PTm 2} {p N r s zF zG a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) :
    Γ ⊢[PRAAx] rectWidth F G p N r s zF zG a b ≐
      subspaceDim (interInd F G) p N (pairT (pairT a zF) (pairT b zG)) := by
  have hall_le : ∀ (i₀ : PTm n), Γ ⊢[PRAAx] le i₀ a ⟶
      fstT (selectRectIter F G p N s zF zG a b (i₀ * s)) ≐
        subspaceDim (interInd F G) p N (pairT (pairT i₀ zF) (pairT b zG)) := fun i₀ => by
    ipra_induct i₀ using [subst_le, PTm.subst_mul, subst_selectRectIter, subst_fstT,
      subst_subspaceDim, subst_pairT]
    · refine .impI ?_
      have hiter0 := (selectRectIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N)
        (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (zero_mul s)).eqTrans
        (selectRectIter_zero (Γ := Γ) F G p N s zF zG a b)
      have hzl := twoFlag_gridZeroLeft hp hF hG
      have hq := Prf.allE b hzl
      simp only [Fm.subst_imp, Fm.subst_eq, subst_le, subst_cellVal,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at hq
      have hD0 := (twoFlagDimTable_at F G p N zF zG zero b).eqSymm.eqTrans (hq.impE hb)
      exact ((fst_congr hiter0).eqTrans ((fst_pair zero zero).eqTrans hD0.eqSymm)).wk
    · ipra_step [ih] with [hp, hF, hG, ha, hb]
        using [subst_le, PTm.subst_mul, subst_selectRectIter, subst_fstT,
          subst_subspaceDim, subst_pairT]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b
      let i' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ i') a' ::
        (le i' a' ⟶
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (i' * s')) ≐
            subspaceDim (interInd F G) p' N' (pairT (pairT i' zF') (pairT b' zG'))) ::
        List.map Fm.shift Γ
      have hi_a : Δ ⊢[PRAAx] lt i' a' := Prf.hyp0
      exact selectRect_row_step hp.wk hF.wk hG.wk ha.wk hb.wk hi_a (ih.wk.impE (le_of_lt hi_a))
  have htail : ∀ (k : PTm n), Γ ⊢[PRAAx]
      fstT (selectRectIter F G p N s zF zG a b ((a + k) * s)) ≐
        fstT (selectRectIter F G p N s zF zG a b (a * s)) := fun k => by
    ipra_induct k using [subst_add, PTm.subst_mul, subst_selectRectIter, subst_fstT]
    · exact fst_congr (selectRectIter_congr (congrMul (add_zero a) (.eqRefl s)))
    · ipra_step [ih] using [subst_add, PTm.subst_mul, subst_selectRectIter, subst_fstT]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b
      let k' : PTm (n + 1) := var 0
      have hsk := selectRectIter_width_const_skip_row (F := F) (G := G) (p := p') (N := N')
        (s := s') (zF := zF') (zG := zG') (a := a') (b := b')
        (le_add_right (Γ := (fstT (selectRectIter F G p' N' s' zF' zG' a' b' ((a' + k') * s')) ≐
          fstT (selectRectIter F G p' N' s' zF' zG' a' b' (a' * s'))) :: List.map Fm.shift Γ) a' k')
      exact (fst_congr (selectRectIter_congr (congrMul (add_succ a' k') (.eqRefl s')))).eqTrans (hsk.eqTrans ih)
  have htop := (fst_congr (selectRectIter_congr (congrMul (eq_add_of_le ha) (.eqRefl s)))).eqTrans
    (htail (monus r a))
  exact htop.eqTrans ((hall_le a).impE (le_refl a))

/-! ## Section 2 — `embedRectCoordIter`, `embedRectCoord`, and `embedRectCoord_spec` -/

private def embedRectStep (F G : PTm 2) : PTm 3 :=
  let param := var 2
  let p := fstT param
  let N := fstT (sndT param)
  let s := fstT (sndT (sndT param))
  let zF := fstT (sndT (sndT (sndT param)))
  let zG := fstT (sndT (sndT (sndT (sndT param))))
  let a := fstT (sndT (sndT (sndT (sndT (sndT param)))))
  let b := fstT (sndT (sndT (sndT (sndT (sndT (sndT param))))))
  let u := sndT (sndT (sndT (sndT (sndT (sndT (sndT param))))))
  let t := var 0
  let v_acc := var 1
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let d_sel := fstT (selectRectIter F G p N s zF zG a b t)
  let i := quo t s
  let j := rem t s
  let w := cellWidth F G p N zF zG i j
  let slice := rem (quo u (pw p d_sel)) (pw p w)
  vertical p d_t w one v_acc (sel (inRect a b i j) slice zero)

/-- Cumulative coordinate embedding `v_t` (height `d_t`) lifting a rectangle coordinate vector `u`
into `𝔽_p^{d_t}` with zeros on cells outside `[0, a) × [0, b)`. -/
def embedRectCoordIter (F G : PTm 2) (p N s zF zG a b u t : PTm n) : PTm n :=
  ap2 (rec2 zero (embedRectStep F G)) t
    (pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b u)))))))

ipra_subst embedRectCoordIter

/-- Embed a rectangle coordinate vector `u` for `[0, a) × [0, b)` into `𝔽_p^N`. -/
def embedRectCoord (F G : PTm 2) (p N r s zF zG a b u : PTm n) : PTm n :=
  embedRectCoordIter F G p N s zF zG a b u (r * s)

ipra_subst embedRectCoord [subst_embedRectCoordIter, PTm.subst_mul]

private theorem embedRectCoordIter_congr {F G : PTm 2} {p N s zF zG a b u t₁ t₂ : PTm n}
    (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] embedRectCoordIter F G p N s zF zG a b u t₁ ≐
      embedRectCoordIter F G p N s zF zG a b u t₂ := by
  ipra_rw [h] using [subst_embedRectCoordIter]

private theorem embedRectCoordIter_zero (F G : PTm 2) (p N s zF zG a b u : PTm n) :
    Γ ⊢[PRAAx] embedRectCoordIter F G p N s zF zG a b u zero ≐ zero := by
  unfold embedRectCoordIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [ConciseIPRA.PTm.subst_zero]
  exact .eqRefl zero

private theorem embedRectCoordIter_succ (F G : PTm 2) (p N s zF zG a b u t : PTm n) :
    let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
    let d_sel := fstT (selectRectIter F G p N s zF zG a b t)
    let i := quo t s
    let j := rem t s
    let w := cellWidth F G p N zF zG i j
    let slice := rem (quo u (pw p d_sel)) (pw p w)
    Γ ⊢[PRAAx] embedRectCoordIter F G p N s zF zG a b u (succ t) ≐
      vertical p d_t w one (embedRectCoordIter F G p N s zF zG a b u t)
        (sel (inRect a b i j) slice zero) := by
  unfold embedRectCoordIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [embedRectStep, subst_vertical, subst_sel, subst_inRect, subst_rem_local, subst_quo_local,
    subst_pw_local, subst_twoFlagBasisIter, subst_selectRectIter, subst_cellWidth,
    subst_fstT, subst_sndT, subst_one_local, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let param := pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b u))))))
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT param ≐ pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b u))))) := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT param) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT s (pairT zF (pairT zG (pairT a (pairT b u)))) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ s := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ pairT zF (pairT zG (pairT a (pairT b u))) := (snd_congr h2).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT param))) ≐ zF := (fst_congr h3).eqTrans (fst_pair _ _)
  have h4 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT param))) ≐ pairT zG (pairT a (pairT b u)) := (snd_congr h3).eqTrans (snd_pair _ _)
  have hzG : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT param)))) ≐ zG := (fst_congr h4).eqTrans (fst_pair _ _)
  have h5 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT param)))) ≐ pairT a (pairT b u) := (snd_congr h4).eqTrans (snd_pair _ _)
  have ha : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT (sndT param))))) ≐ a := (fst_congr h5).eqTrans (fst_pair _ _)
  have h6 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT (sndT param))))) ≐ pairT b u := (snd_congr h5).eqTrans (snd_pair _ _)
  have hb : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT (sndT (sndT param)))))) ≐ b := (fst_congr h6).eqTrans (fst_pair _ _)
  have hu : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT (sndT (sndT param)))))) ≐ u := (snd_congr h6).eqTrans (snd_pair _ _)
  have hi := quo_congr_both (.eqRefl t) hs
  have hj := rem_congr_both (.eqRefl t) hs
  have hdt := fst_congr (twoFlagBasisIter_congr_all (F := F) (G := G) (t := t) hp hN hs hzF hzG)
  have hds := fst_congr (selectRectIter_congr_all (F := F) (G := G) (t := t) hp hN hs hzF hzG ha hb)
  have hw := cellWidth_congr (F := F) (G := G) hp hN hzF hzG hi hj
  have hslice := rem_congr_both (quo_congr_both hu (pw_congr_both hp hds)) (pw_congr_both hp hw)
  have hcond := inRect_congr ha hb hi hj
  exact vertical_congr_all hp hdt hw (.eqRefl _) (sel_congr hcond hslice (.eqRefl zero))

private theorem embedRectCoordIter_inv_step {F G : PTm 2} {p N r s zF zG a b u t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ht : Γ ⊢[PRAAx] lt t (r * s))
    (hprev : Γ ⊢[PRAAx]
      lt (embedRectCoordIter F G p N s zF zG a b u t)
        (size p (fstT (twoFlagBasisIter F G p N s zF zG t)) one) ⋏
      (mul p N (fstT (twoFlagBasisIter F G p N s zF zG t)) one
          (sndT (twoFlagBasisIter F G p N s zF zG t))
          (embedRectCoordIter F G p N s zF zG a b u t) ≐
        mul p N (fstT (selectRectIter F G p N s zF zG a b t)) one
          (sndT (selectRectIter F G p N s zF zG a b t))
          (rem u (pw p (fstT (selectRectIter F G p N s zF zG a b t)))))) :
    Γ ⊢[PRAAx]
      lt (embedRectCoordIter F G p N s zF zG a b u (succ t))
        (size p (fstT (twoFlagBasisIter F G p N s zF zG (succ t))) one) ⋏
      (mul p N (fstT (twoFlagBasisIter F G p N s zF zG (succ t))) one
          (sndT (twoFlagBasisIter F G p N s zF zG (succ t)))
          (embedRectCoordIter F G p N s zF zG a b u (succ t)) ≐
        mul p N (fstT (selectRectIter F G p N s zF zG a b (succ t))) one
          (sndT (selectRectIter F G p N s zF zG a b (succ t)))
          (rem u (pw p (fstT (selectRectIter F G p N s zF zG a b (succ t)))))) := by
  have hMt_lt := twoFlagBasisIter_lt_qf hp hF hG (le_of_lt ht)
  have hSt_lt := selectRectIter_lt (a := a) (b := b) hp hF hG (le_of_lt ht)
  have hb_st := twoFlagBasisIter_succ (Γ := Γ) F G p N s zF zG t
  have hv_st := embedRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b u t
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let M_t := sndT (twoFlagBasisIter F G p N s zF zG t)
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let S_t := sndT (selectRectIter F G p N s zF zG a b t)
  let v_t := embedRectCoordIter F G p N s zF zG a b u t
  let w := cellWidth F G p N zF zG (quo t s) (rem t s)
  let V := cellFrame F G p N zF zG (quo t s) (rem t s)
  let sl := sel (inRect a b (quo t s) (rem t s)) (rem (quo u (pw p d_s)) (pw p w)) zero
  have hd_next := (fst_congr hb_st).eqTrans (fst_pair (d_t + w) (horizontal p N d_t M_t V))
  have hM_next := (snd_congr hb_st).eqTrans (snd_pair (d_t + w) (horizontal p N d_t M_t V))
  have hlt_new := lt_congr hv_st.eqSymm (size_congr_rows hd_next.eqSymm)
    (vertical_lt one v_t sl h1 (.eqRefl (d_t + w)))
  have hm_rewrite : Γ ⊢[PRAAx]
      mul p N (fstT (twoFlagBasisIter F G p N s zF zG (succ t))) one
        (sndT (twoFlagBasisIter F G p N s zF zG (succ t)))
        (embedRectCoordIter F G p N s zF zG a b u (succ t)) ≐
      add p N one (mul p N d_t one M_t v_t) (mul p N w one V sl) :=
    (mul_congr_lAB hd_next hM_next hv_st).eqTrans
      (mul_horizontal_vertical one V v_t sl h1 (.eqRefl (d_t + w)) hMt_lt)
  refine .andI hlt_new ?_
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout]
      with [h1, hprev, hSt_lt, hm_rewrite]
  · have hs_st := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hin.andE₁ hin.andE₂.andE₁
    have hds_next := (fst_congr hs_st).eqTrans (fst_pair (d_s + w) (horizontal p N d_s S_t V))
    have hS_next := (snd_congr hs_st).eqTrans (snd_pair (d_s + w) (horizontal p N d_s S_t V))
    have hsel_eq := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one (rem (quo u (pw p d_s)) (pw p w)) zero)
    have hmL := hm_rewrite.eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N one
        hprev.andE₂
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N w one (.eqRefl V) hsel_eq))
    have hrecon := vertical_rem_pow_split (p := p) (m := d_s) (a := w) (x := u) h1
    have h2' := mul_congr_lAB (p := p) (m := N) (k := one) hds_next hS_next (rem_congr_both (.eqRefl u) (pw_congr_exp (p := p) hds_next))
    have hmR := h2'.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq
          p N (d_s + w) one (.eqRefl (horizontal p N d_s S_t V)) hrecon.eqSymm).eqTrans
        (mul_horizontal_vertical one V (rem u (pw p d_s)) (rem (quo u (pw p d_s)) (pw p w)) h1 (.eqRefl (d_s + w)) hSt_lt))
    exact hmL.eqTrans hmR.eqSymm
  · have hs_st := selectRectIter_succ_out (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hout.andE₁
    have hds_next := fst_congr hs_st
    have hS_next := snd_congr hs_st
    have hsel_eq := (sel_congr_cond hout.andE₂).eqTrans (sel_zero (rem (quo u (pw p d_s)) (pw p w)) zero)
    have hmL := hm_rewrite.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_eq p N one
          hprev.andE₂
          ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N w one (.eqRefl V) hsel_eq).eqTrans
            (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N w one V h1))).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.add_zero h1
          (mul_lt N d_s one S_t (rem u (pw p d_s)) h1)))
    have hmR := mul_congr_lAB (p := p) (m := N) (k := one) hds_next hS_next (rem_congr_both (.eqRefl u) (pw_congr_exp (p := p) hds_next))
    exact hmL.eqTrans hmR.eqSymm

private theorem embedRectCoordIter_inv {F G : PTm 2} {p N r s zF zG a b u t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (ht : Γ ⊢[PRAAx] le t (r * s)) :
    let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
    let M_t := sndT (twoFlagBasisIter F G p N s zF zG t)
    let d_sel := fstT (selectRectIter F G p N s zF zG a b t)
    let S_t := sndT (selectRectIter F G p N s zF zG a b t)
    let v_t := embedRectCoordIter F G p N s zF zG a b u t
    Γ ⊢[PRAAx] lt v_t (size p d_t one) ⋏
      (mul p N d_t one M_t v_t ≐ mul p N d_sel one S_t (rem u (pw p d_sel))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall : ∀ (t₀ : PTm n), Γ ⊢[PRAAx] le t₀ (r * s) ⟶
      lt (embedRectCoordIter F G p N s zF zG a b u t₀)
        (size p (fstT (twoFlagBasisIter F G p N s zF zG t₀)) one) ⋏
      (mul p N (fstT (twoFlagBasisIter F G p N s zF zG t₀)) one
          (sndT (twoFlagBasisIter F G p N s zF zG t₀))
          (embedRectCoordIter F G p N s zF zG a b u t₀) ≐
        mul p N (fstT (selectRectIter F G p N s zF zG a b t₀)) one
          (sndT (selectRectIter F G p N s zF zG a b t₀))
          (rem u (pw p (fstT (selectRectIter F G p N s zF zG a b t₀))))) := fun t₀ => by
    ipra_induct t₀ using [subst_le, subst_embedRectCoordIter, subst_twoFlagBasisIter,
      subst_selectRectIter, subst_fstT, subst_sndT, subst_size, subst_mul,
      subst_rem_local, subst_pw_local]
    · refine .impI ?_
      have hb0 := twoFlagBasisIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG
      have hs0 := selectRectIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
      have hv0 := embedRectCoordIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b u
      have hd0 := (fst_congr hb0).eqTrans (fst_pair zero zero)
      have hds0 := (fst_congr hs0).eqTrans (fst_pair zero zero)
      have hlt0 := lt_congr hv0.eqSymm (size_congr_rows hd0.eqSymm) (zero_lt zero one h1.wk)
      let Δ0 := le zero (r * s) :: Γ
      let d0 := fstT (twoFlagBasisIter F G p N s zF zG zero)
      let M0 := sndT (twoFlagBasisIter F G p N s zF zG zero)
      have hmL : Δ0 ⊢[PRAAx] mul p N d0 one M0 (embedRectCoordIter F G p N s zF zG a b u zero) ≐ zero :=
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq
          p N d0 one (.eqRefl M0) hv0).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N d0 one M0 h1.wk)
      have hr0 : (le zero (r * s) :: Γ) ⊢[PRAAx]
          rem u (pw p (fstT (selectRectIter F G p N s zF zG a b zero))) ≐ zero := by
        have h1' := rem_congr_both (.eqRefl u) ((pw_congr_exp hds0).eqTrans (pw_zero p))
        exact h1'.eqTrans (rem_one_local u)
      let ds0 := fstT (selectRectIter F G p N s zF zG a b zero)
      let S0 := sndT (selectRectIter F G p N s zF zG a b zero)
      have hmR : Δ0 ⊢[PRAAx] mul p N ds0 one S0
          (rem u (pw p ds0)) ≐ zero :=
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq
          p N ds0 one (.eqRefl S0) hr0).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N ds0 one S0 h1.wk)
      exact .andI hlt0 (hmL.eqTrans hmR.eqSymm)
    · ipra_step [ih] with [hp, h1, hF, hG]
        using [subst_le, subst_embedRectCoordIter, subst_twoFlagBasisIter,
          subst_selectRectIter, subst_fstT, subst_sndT, subst_size, subst_mul,
          subst_rem_local, subst_pw_local]
      let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b; let u' := Syn.shift u
      let t' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ t') (r' * s') ::
        (le t' (r' * s') ⟶
          lt (embedRectCoordIter F G p' N' s' zF' zG' a' b' u' t')
            (size p' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t')) one) ⋏
          (mul p' N' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t')) one
              (sndT (twoFlagBasisIter F G p' N' s' zF' zG' t'))
              (embedRectCoordIter F G p' N' s' zF' zG' a' b' u' t') ≐
            mul p' N' (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t')) one
              (sndT (selectRectIter F G p' N' s' zF' zG' a' b' t'))
              (rem u' (pw p' (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t')))))) ::
        List.map Fm.shift Γ
      have ht_lt : Δ ⊢[PRAAx] lt t' (r' * s') := Prf.hyp0
      have hprev := ih.wk.impE (le_of_lt ht_lt)
      exact embedRectCoordIter_inv_step hp.wk h1.wk hF.wk hG.wk ht_lt hprev
  exact (hall t).impE ht

private theorem embedRectCoordIter_lt_all (F G : PTm 2)
    (p N s zF zG a b u t : PTm n) (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (embedRectCoordIter F G p N s zF zG a b u t)
      (size p (fstT (twoFlagBasisIter F G p N s zF zG t)) one) := by
  ipra_induct t using [subst_embedRectCoordIter, subst_twoFlagBasisIter, subst_fstT, subst_size]
  · exact lt_congr (embedRectCoordIter_zero F G p N s zF zG a b u).eqSymm
      (size_congr_rows ((fst_congr (twoFlagBasisIter_zero F G p N s zF zG)).eqTrans (fst_pair zero zero)).eqSymm)
      (zero_lt zero one h1)
  · ipra_step [_ih] with [h1] using [subst_embedRectCoordIter, subst_twoFlagBasisIter, subst_fstT, subst_size]
    let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
    let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
    let u' := Syn.shift u; let t' : PTm (n + 1) := var 0
    let Δ := (lt (embedRectCoordIter F G p' N' s' zF' zG' a' b' u' t') (size p' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t')) one)) :: List.map Fm.shift Γ
    have hv := embedRectCoordIter_succ (Γ := Δ) F G p' N' s' zF' zG' a' b' u' t'
    have hd := (fst_congr (twoFlagBasisIter_succ (Γ := Δ) F G p' N' s' zF' zG' t')).eqTrans (fst_pair _ _)
    exact lt_congr hv.eqSymm (size_congr_rows hd.eqSymm) (vertical_lt one _ _ h1 (.eqRefl _))

private theorem embedRectCoordIter_prefix_one_step {F G : PTm 2} {p N s zF zG a b u t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rem (embedRectCoordIter F G p N s zF zG a b u (succ t))
      (pw p (fstT (twoFlagBasisIter F G p N s zF zG t))) ≐
      embedRectCoordIter F G p N s zF zG a b u t := by
  have hv_st := embedRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b u t
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let w := cellWidth F G p N zF zG (quo t s) (rem t s)
  let sl_u := rem (quo u (pw p d_s)) (pw p w)
  let v_t := embedRectCoordIter F G p N s zF zG a b u t
  have hvt_lt : Γ ⊢[PRAAx] lt v_t (pw p d_t) :=
    lt_congr (.eqRefl v_t) (size_vec_eq_pw p d_t) (embedRectCoordIter_lt_all F G p N s zF zG a b u t h1)
  have hslice_lt : Γ ⊢[PRAAx] lt (sel (inRect a b (quo t s) (rem t s)) sl_u zero) (pw p w) := by
    ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout] with [h1]
    · exact lt_congr ((sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one sl_u zero)).eqSymm (.eqRefl (pw p w))
        (div_mod_at (pw_pos_succ p w h1)).andE₂
    · exact lt_congr ((sel_congr_cond hout.andE₂).eqTrans (sel_zero sl_u zero)).eqSymm (.eqRefl (pw p w))
        (pw_vec_pos p w h1)
  have hv_eq := (rem_congr_both hv_st (.eqRefl (pw p d_t))).eqTrans
    (rem_congr_both (vertical_one_eq h1 hvt_lt hslice_lt) (.eqRefl (pw p d_t)))
  exact hv_eq.eqTrans (pair_snd (pw_pos_succ p d_t h1) hvt_lt)

private theorem embedRectCoordIter_prefix {F G : PTm 2} {p N r s zF zG a b u t₁ t₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (h12 : Γ ⊢[PRAAx] le t₁ t₂) (_h2 : Γ ⊢[PRAAx] le t₂ (r * s)) :
    let d₁ := fstT (twoFlagBasisIter F G p N s zF zG t₁)
    Γ ⊢[PRAAx] rem (embedRectCoordIter F G p N s zF zG a b u t₂) (pw p d₁) ≐
      embedRectCoordIter F G p N s zF zG a b u t₁ := by

  have hall_k : ∀ (k : PTm n), Γ ⊢[PRAAx]
      le (fstT (twoFlagBasisIter F G p N s zF zG t₁))
        (fstT (twoFlagBasisIter F G p N s zF zG (t₁ + k))) ⋏
      (rem (embedRectCoordIter F G p N s zF zG a b u (t₁ + k))
          (pw p (fstT (twoFlagBasisIter F G p N s zF zG t₁))) ≐
        embedRectCoordIter F G p N s zF zG a b u t₁) := fun k => by
    ipra_induct k using [subst_le, subst_add, subst_twoFlagBasisIter, subst_embedRectCoordIter,
      subst_fstT, subst_rem_local, subst_pw_local]
    · have hvt_lt : Γ ⊢[PRAAx] lt (embedRectCoordIter F G p N s zF zG a b u t₁)
          (pw p (fstT (twoFlagBasisIter F G p N s zF zG t₁))) := by
        have h := embedRectCoordIter_zero (Γ := Γ) F G p N s zF zG a b u
        have hlen : ∀ (m : PTm n), Γ ⊢[PRAAx]
            lt (embedRectCoordIter F G p N s zF zG a b u m)
              (size p (fstT (twoFlagBasisIter F G p N s zF zG m)) one) := fun m => by
          ipra_induct m using [subst_embedRectCoordIter, subst_twoFlagBasisIter, subst_fstT, subst_size]
          · exact lt_congr h.eqSymm
              (size_congr_rows ((fst_congr (twoFlagBasisIter_zero F G p N s zF zG)).eqTrans (fst_pair zero zero)).eqSymm)
              (zero_lt zero one h1)
          · ipra_step [_ih] with [h1] using [subst_embedRectCoordIter, subst_twoFlagBasisIter, subst_fstT, subst_size]
            let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
            let zF' := Syn.shift zF; let zG' := Syn.shift zG
            let a' := Syn.shift a; let b' := Syn.shift b; let u' := Syn.shift u
            let t' : PTm (n + 1) := var 0
            exact lt_congr (embedRectCoordIter_succ F G p' N' s' zF' zG' a' b' u' t').eqSymm
              (size_congr_rows ((fst_congr (twoFlagBasisIter_succ F G p' N' s' zF' zG' t')).eqTrans (fst_pair _ _)).eqSymm)
              (vertical_lt one _ _ h1 (.eqRefl _))
        exact lt_congr (.eqRefl _) (size_vec_eq_pw p _) (hlen t₁)
      have hb0 := twoFlagBasisIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (add_zero t₁)
      have hv0 := embedRectCoordIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (u := u) (add_zero t₁)
      exact .andI (le_congr (.eqRefl _) (fst_congr hb0).eqSymm (le_refl _))
        ((rem_congr_both hv0 (.eqRefl _)).eqTrans (rem_of_lt (pw_pos_succ p _ h1) hvt_lt))
    · ipra_step [ih] with [h1] using [subst_le, subst_add, subst_twoFlagBasisIter, subst_embedRectCoordIter,
        subst_fstT, subst_rem_local, subst_pw_local]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG
      let a' := Syn.shift a; let b' := Syn.shift b; let u' := Syn.shift u
      let t₁' := Syn.shift t₁; let k' : PTm (n + 1) := var 0
      let Δk := (le (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t₁'))
          (fstT (twoFlagBasisIter F G p' N' s' zF' zG' (t₁' + k'))) ⋏
        (rem (embedRectCoordIter F G p' N' s' zF' zG' a' b' u' (t₁' + k'))
            (pw p' (fstT (twoFlagBasisIter F G p' N' s' zF' zG' t₁'))) ≐
          embedRectCoordIter F G p' N' s' zF' zG' a' b' u' t₁')) :: List.map Fm.shift Γ
      have hb_s := (fst_congr (twoFlagBasisIter_succ (Γ := Δk) F G p' N' s' zF' zG' (t₁' + k'))).eqTrans (fst_pair _ _)
      have hle_new := le_trans ih.andE₁ (le_congr (.eqRefl _) hb_s.eqSymm (le_add_right _ _))
      have hb_c := twoFlagBasisIter_congr (Γ := Δk) (F := F) (G := G) (p := p') (N := N') (s := s') (zF := zF') (zG := zG') (add_succ t₁' k')
      have hv_c := embedRectCoordIter_congr (Γ := Δk) (F := F) (G := G) (p := p') (N := N') (s := s') (zF := zF') (zG := zG') (a := a') (b := b') (u := u') (add_succ t₁' k')
      have hst_cur := embedRectCoordIter_prefix_one_step (F := F) (G := G) (p := p') (N := N') (s := s') (zF := zF') (zG := zG') (a := a') (b := b') (u := u') (t := t₁' + k') h1
      have hrem_new := (rem_rem_pw h1 ih.andE₁).eqSymm.eqTrans
        ((rem_congr_both hst_cur (.eqRefl _)).eqTrans ih.andE₂)
      exact .andI (le_congr (.eqRefl _) (fst_congr hb_c).eqSymm hle_new)
        ((rem_congr_both hv_c (.eqRefl _)).eqTrans hrem_new)
  have hres := (hall_k (monus t₂ t₁)).andE₂
  have hv_eq := embedRectCoordIter_congr (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (u := u)
    (eq_add_of_le h12)
  exact (rem_congr_both hv_eq (.eqRefl _)).eqTrans hres

/-- Full specification of `embedRectCoord`: it produces a vector in `𝔽_p^N`, intertwines
`twoFlagBasis` with `rectFrame`, and vanishes at every column outside `[0, a) × [0, b)`. -/
theorem embedRectCoord_spec {F G : PTm 2} {p N r s zF zG a b u : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hu : Γ ⊢[PRAAx] lt u (size p (rectWidth F G p N r s zF zG a b) one)) :
    let P := twoFlagBasis F G p N r s zF zG
    let M_rect := rectFrame F G p N r s zF zG a b
    let w_rect := rectWidth F G p N r s zF zG a b
    let v := embedRectCoord F G p N r s zF zG a b u
    Γ ⊢[PRAAx] lt v (size p N one) ⋏
      (mul p N N one P v ≐ mul p N w_rect one M_rect u) ⋏
      Fm.all (lt (var 0) (Syn.shift N) ⟶
        (le (Syn.shift a) (quo (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s)) ⋎
          le (Syn.shift b) (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s))) ⟶
        entry (Syn.shift p) (Syn.shift N) (Syn.shift v) (var 0) zero ≐ zero) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hd_N := (twoFlagBasis_spec hp hF hG).andE₁
  have hinv := embedRectCoordIter_inv (a := a) (b := b) (u := u) hp hF hG (le_refl (r * s))
  have hv_lt : Γ ⊢[PRAAx] lt (embedRectCoord F G p N r s zF zG a b u) (size p N one) :=
    lt_congr (.eqRefl _) (size_congr_rows hd_N) hinv.andE₁
  have hu_rem : Γ ⊢[PRAAx] rem u (pw p (rectWidth F G p N r s zF zG a b)) ≐ u :=
    rem_of_lt (pw_pos_succ p _ h1) (lt_congr (.eqRefl u) (size_vec_eq_pw p _) hu)
  have hmul : Γ ⊢[PRAAx]
      mul p N N one (twoFlagBasis F G p N r s zF zG) (embedRectCoord F G p N r s zF zG a b u) ≐
      mul p N (rectWidth F G p N r s zF zG a b) one (rectFrame F G p N r s zF zG a b) u := by
    have hL : Γ ⊢[PRAAx]
        mul p N N one (twoFlagBasis F G p N r s zF zG) (embedRectCoord F G p N r s zF zG a b u) ≐
        mul p N (fstT (twoFlagBasisIter F G p N s zF zG (r * s))) one
          (sndT (twoFlagBasisIter F G p N s zF zG (r * s)))
          (embedRectCoord F G p N r s zF zG a b u) := by
      exact mul_congr_lAB hd_N.eqSymm (.eqRefl (twoFlagBasis F G p N r s zF zG))
        (.eqRefl (embedRectCoord F G p N r s zF zG a b u))
    exact hL.eqTrans (hinv.andE₂.eqTrans
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N _ one (.eqRefl _) hu_rem))
  refine .andI hv_lt (.andI hmul ?_)
  ipra_enter [hc, hout] with [hp, h1, hF, hG, hd_N]
    using [subst_lt, subst_le, subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry, subst_embedRectCoord]
  let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
  let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
  let u' := Syn.shift u; let c : PTm (n + 1) := var 0
  let t := colCellIdx F G p' N' r' s' zF' zG' c
  have hcs := colCellIdx_spec hp hF hG hc
  let Δc := (le a' (quo t s') ⋎ le b' (rem t s')) :: lt c N' :: List.map Fm.shift Γ
  have hdt := (fst_congr (twoFlagBasisIter_succ (Γ := Δc) F G p' N' s' zF' zG' t)).eqTrans (fst_pair _ _)
  let d_t := fstT (twoFlagBasisIter F G p' N' s' zF' zG' t)
  let w := cellWidth F G p' N' zF' zG' (quo t s') (rem t s')
  have hpref := embedRectCoordIter_prefix (F := F) (G := G) (p := p') (N := N') (r := r') (s := s')
    (zF := zF') (zG := zG') (a := a') (b := b') (u := u') h1 hcs.andE₁ (le_refl (r' * s'))
  have hvt1 := embedRectCoordIter_succ (Γ := Δc) F G p' N' s' zF' zG' a' b' u' t
  have hsel0 := (sel_congr_cond (inRect_of_ge hout)).eqTrans
    (sel_zero (rem (quo u' (pw p' (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t)))) (pw p' w)) zero)
  have hvt_eq := hvt1.eqTrans (vertical_congr_args (.eqRefl d_t) (.eqRefl w) (.eqRefl _) hsel0)
  have hvt_lt := lt_congr (.eqRefl _) (size_vec_eq_pw p' d_t)
    (embedRectCoordIter_inv (a := a') (b := b') (u := u') hp hF hG (le_of_lt hcs.andE₁)).andE₁
  have hslice_zero := slice_of_prefix h1 hvt_lt (pw_vec_pos p' w h1)
    ((rem_congr_both (.eqRefl _) (pw_congr_exp hdt)).eqSymm.eqTrans (hpref.eqTrans hvt_eq))
  have hc_split := eq_add_of_le hcs.andE₂.andE₁
  have hidx_lt : _ ⊢[PRAAx] lt (monus c d_t) w :=
    Order.lt_of_add_lt_add_left (lt_congr hc_split (.eqRefl (d_t + w)) (lt_congr (.eqRefl c) hdt hcs.andE₂.andE₂.andE₁))
  have he_slice :=
    (entry_congr_row (p := p') (N := N')
      (M := embedRectCoord F G p' N' r' s' zF' zG' a' b' u') (c := zero) hc_split).eqTrans
      (entry_of_slice (W := embedRectCoord F G p' N' r' s' zF' zG' a' b' u') h1 hidx_lt)
  have he_zero : Δc ⊢[PRAAx] entry p' w zero (monus c d_t) zero ≐ zero := by
    have hall := (col_eq_zero_iff (p := p') (N := w) (v := zero) h1 (zero_lt w one h1)).mp (.eqRefl zero)
    have hq := Prf.allE (monus c d_t) hall
    simp only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_entry, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hq
    exact hq.impE hidx_lt
  exact he_slice.eqTrans ((entry_congr_mat hslice_zero).eqTrans he_zero)
where
  entry_congr_row {p N M r₁ r₂ c : PTm (n + 1)} {Δ : List (Fm PTm (n + 1))}
      (hr : Δ ⊢[PRAAx] r₁ ≐ r₂) : Δ ⊢[PRAAx] entry p N M r₁ c ≐ entry p N M r₂ c := by
    ipra_rw [hr] using [subst_entry]

/-! ## Section 3 — `restrictRectCoordIter`, `restrictRectCoord`, and `restrictRectCoord_embed_eq` -/

private def restrictRectStep (F G : PTm 2) : PTm 3 :=
  let param := var 2
  let p := fstT param
  let N := fstT (sndT param)
  let s := fstT (sndT (sndT param))
  let zF := fstT (sndT (sndT (sndT param)))
  let zG := fstT (sndT (sndT (sndT (sndT param))))
  let a := fstT (sndT (sndT (sndT (sndT (sndT param)))))
  let b := fstT (sndT (sndT (sndT (sndT (sndT (sndT param))))))
  let wv := sndT (sndT (sndT (sndT (sndT (sndT (sndT param))))))
  let t := var 0
  let u_acc := var 1
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let d_sel := fstT (selectRectIter F G p N s zF zG a b t)
  let i := quo t s
  let j := rem t s
  let cw := cellWidth F G p N zF zG i j
  let slice := rem (quo wv (pw p d_t)) (pw p cw)
  sel (inRect a b i j) (vertical p d_sel cw one u_acc slice) u_acc

/-- Cumulative coordinate restriction `u_t` (height `d_sel(t)`) projecting `w ∈ 𝔽_p^N` onto
the columns belonging to cells in `[0, a) × [0, b)`. -/
def restrictRectCoordIter (F G : PTm 2) (p N s zF zG a b wv t : PTm n) : PTm n :=
  ap2 (rec2 zero (restrictRectStep F G)) t
    (pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b wv)))))))

ipra_subst restrictRectCoordIter

/-- Project a coordinate vector `w ∈ 𝔽_p^N` onto the rectangle `[0, a) × [0, b)`. -/
def restrictRectCoord (F G : PTm 2) (p N r s zF zG a b wv : PTm n) : PTm n :=
  restrictRectCoordIter F G p N s zF zG a b wv (r * s)

ipra_subst restrictRectCoord [subst_restrictRectCoordIter, PTm.subst_mul]

private theorem restrictRectCoordIter_congr {F G : PTm 2} {p N s zF zG a b wv t₁ t₂ : PTm n}
    (h : Γ ⊢[PRAAx] t₁ ≐ t₂) :
    Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b wv t₁ ≐
      restrictRectCoordIter F G p N s zF zG a b wv t₂ := by
  ipra_rw [h] using [subst_restrictRectCoordIter]

private theorem restrictRectCoordIter_zero (F G : PTm 2) (p N s zF zG a b wv : PTm n) :
    Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b wv zero ≐ zero := by
  unfold restrictRectCoordIter
  refine (rec2_zero _ _ _).eqTrans ?_
  simp only [ConciseIPRA.PTm.subst_zero]
  exact .eqRefl zero

private theorem restrictRectCoordIter_succ (F G : PTm 2) (p N s zF zG a b wv t : PTm n) :
    let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
    let d_sel := fstT (selectRectIter F G p N s zF zG a b t)
    let i := quo t s
    let j := rem t s
    let cw := cellWidth F G p N zF zG i j
    let slice := rem (quo wv (pw p d_t)) (pw p cw)
    Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b wv (succ t) ≐
      sel (inRect a b i j)
        (vertical p d_sel cw one (restrictRectCoordIter F G p N s zF zG a b wv t) slice)
        (restrictRectCoordIter F G p N s zF zG a b wv t) := by
  unfold restrictRectCoordIter
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [restrictRectStep, subst_sel, subst_inRect, subst_vertical, subst_rem_local,
    subst_quo_local, subst_pw_local, subst_twoFlagBasisIter, subst_selectRectIter,
    subst_cellWidth, subst_fstT, subst_sndT, subst_one_local, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  let param := pairT p (pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b wv))))))
  have hp : Γ ⊢[PRAAx] fstT param ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT param ≐ pairT N (pairT s (pairT zF (pairT zG (pairT a (pairT b wv))))) := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT param) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT param) ≐ pairT s (pairT zF (pairT zG (pairT a (pairT b wv)))) := (snd_congr h1).eqTrans (snd_pair _ _)
  have hs : Γ ⊢[PRAAx] fstT (sndT (sndT param)) ≐ s := (fst_congr h2).eqTrans (fst_pair _ _)
  have h3 : Γ ⊢[PRAAx] sndT (sndT (sndT param)) ≐ pairT zF (pairT zG (pairT a (pairT b wv))) := (snd_congr h2).eqTrans (snd_pair _ _)
  have hzF : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT param))) ≐ zF := (fst_congr h3).eqTrans (fst_pair _ _)
  have h4 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT param))) ≐ pairT zG (pairT a (pairT b wv)) := (snd_congr h3).eqTrans (snd_pair _ _)
  have hzG : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT param)))) ≐ zG := (fst_congr h4).eqTrans (fst_pair _ _)
  have h5 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT param)))) ≐ pairT a (pairT b wv) := (snd_congr h4).eqTrans (snd_pair _ _)
  have ha : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT (sndT param))))) ≐ a := (fst_congr h5).eqTrans (fst_pair _ _)
  have h6 : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT (sndT param))))) ≐ pairT b wv := (snd_congr h5).eqTrans (snd_pair _ _)
  have hb : Γ ⊢[PRAAx] fstT (sndT (sndT (sndT (sndT (sndT (sndT param)))))) ≐ b := (fst_congr h6).eqTrans (fst_pair _ _)
  have hwv : Γ ⊢[PRAAx] sndT (sndT (sndT (sndT (sndT (sndT (sndT param)))))) ≐ wv := (snd_congr h6).eqTrans (snd_pair _ _)
  have hi := quo_congr_both (.eqRefl t) hs
  have hj := rem_congr_both (.eqRefl t) hs
  have hdt := fst_congr (twoFlagBasisIter_congr_all (F := F) (G := G) (t := t) hp hN hs hzF hzG)
  have hds := fst_congr (selectRectIter_congr_all (F := F) (G := G) (t := t) hp hN hs hzF hzG ha hb)
  have hcw := cellWidth_congr (F := F) (G := G) hp hN hzF hzG hi hj
  have hslice := rem_congr_both (quo_congr_both hwv (pw_congr_both hp hdt)) (pw_congr_both hp hcw)
  have hcond := inRect_congr ha hb hi hj
  exact sel_congr hcond (vertical_congr_all hp hds hcw (.eqRefl _) hslice) (.eqRefl _)

private theorem restrictRectCoordIter_lt_step {F G : PTm 2} {p N s zF zG a b wv t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (ih : Γ ⊢[PRAAx] lt (restrictRectCoordIter F G p N s zF zG a b wv t)
      (size p (fstT (selectRectIter F G p N s zF zG a b t)) one)) :
    Γ ⊢[PRAAx] lt (restrictRectCoordIter F G p N s zF zG a b wv (succ t))
      (size p (fstT (selectRectIter F G p N s zF zG a b (succ t))) one) := by
  have hrt := restrictRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b wv t
  let r_t := restrictRectCoordIter F G p N s zF zG a b wv t
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let cw := cellWidth F G p N zF zG (quo t s) (rem t s)
  let sl := rem (quo wv (pw p d_t)) (pw p cw)
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout] with [h1, ih, hrt]
  · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hin.andE₁ hin.andE₂.andE₁
    have hd := (fst_congr hst).eqTrans (fst_pair (d_s + cw) _)
    have hsel := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one (vertical p d_s cw one r_t sl) r_t)
    exact lt_congr (hrt.eqTrans hsel).eqSymm (size_congr_rows hd.eqSymm) (vertical_lt one r_t sl h1 (.eqRefl (d_s + cw)))
  · have hst := selectRectIter_succ_out (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hout.andE₁
    have hd := fst_congr hst
    have hsel := (sel_congr_cond hout.andE₂).eqTrans (sel_zero (vertical p d_s cw one r_t sl) r_t)
    exact lt_congr (hrt.eqTrans hsel).eqSymm (size_congr_rows hd.eqSymm) ih

private theorem restrictRectCoordIter_lt {F G : PTm 2} {p N s zF zG a b wv t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (restrictRectCoordIter F G p N s zF zG a b wv t)
      (size p (fstT (selectRectIter F G p N s zF zG a b t)) one) := by
  ipra_induct t using [subst_restrictRectCoordIter, subst_selectRectIter, subst_fstT, subst_size]
  · exact lt_congr (restrictRectCoordIter_zero F G p N s zF zG a b wv).eqSymm
      (size_congr_rows ((fst_congr (selectRectIter_zero F G p N s zF zG a b)).eqTrans (fst_pair zero zero)).eqSymm)
      (zero_lt zero one h1)
  · ipra_step [ih] with [h1] using [subst_restrictRectCoordIter, subst_selectRectIter, subst_fstT, subst_size]
    exact restrictRectCoordIter_lt_step h1 ih

private theorem restrictRectCoordIter_prefix_step {F G : PTm 2} {p N s zF zG a b wv t₁ k : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (ih : Γ ⊢[PRAAx]
      le (fstT (selectRectIter F G p N s zF zG a b t₁))
        (fstT (selectRectIter F G p N s zF zG a b (t₁ + k))) ⋏
      (rem (restrictRectCoordIter F G p N s zF zG a b wv (t₁ + k))
          (pw p (fstT (selectRectIter F G p N s zF zG a b t₁))) ≐
        restrictRectCoordIter F G p N s zF zG a b wv t₁)) :
    Γ ⊢[PRAAx]
      le (fstT (selectRectIter F G p N s zF zG a b t₁))
        (fstT (selectRectIter F G p N s zF zG a b (t₁ + succ k))) ⋏
      (rem (restrictRectCoordIter F G p N s zF zG a b wv (t₁ + succ k))
          (pw p (fstT (selectRectIter F G p N s zF zG a b t₁))) ≐
        restrictRectCoordIter F G p N s zF zG a b wv t₁) := by
  let tc := t₁ + k
  have hs_c := selectRectIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (add_succ t₁ k)
  have hr_c := restrictRectCoordIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) (add_succ t₁ k)
  have hrt := restrictRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b wv tc
  ipra_cases (inRect_cases a b (quo tc s) (rem tc s)) as [hin, hout] with [h1, ih, hs_c, hr_c, hrt]
  · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := tc) hin.andE₁ hin.andE₂.andE₁
    have hds := (fst_congr hst).eqTrans (fst_pair _ _)
    let u_tc := restrictRectCoordIter F G p N s zF zG a b wv tc
    let d_s := fstT (selectRectIter F G p N s zF zG a b tc)
    let d_t := fstT (twoFlagBasisIter F G p N s zF zG tc)
    let cw := cellWidth F G p N zF zG (quo tc s) (rem tc s)
    let sl := rem (quo wv (pw p d_t)) (pw p cw)
    have hsel := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one (vertical p d_s cw one u_tc sl) u_tc)
    have hle_new := le_trans ih.andE₁ (le_congr (.eqRefl _) hds.eqSymm (le_add_right d_s cw))
    have hlt_u := lt_congr (.eqRefl u_tc) (size_vec_eq_pw p d_s)
      (restrictRectCoordIter_lt (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) (t := tc) h1)
    have hlt_sl := (div_mod_at (x := quo wv (pw p d_t)) (pw_pos_succ p cw h1)).andE₂
    have hstep_r := (rem_congr_both (hrt.eqTrans hsel) (.eqRefl (pw p d_s))).eqTrans
      ((rem_congr_both (vertical_one_eq h1 hlt_u hlt_sl) (.eqRefl (pw p d_s))).eqTrans
        (pair_snd (pw_pos_succ p d_s h1) hlt_u))
    have hrem_new := (rem_rem_pw h1 ih.andE₁).eqSymm.eqTrans
      ((rem_congr_both hstep_r (.eqRefl _)).eqTrans ih.andE₂)
    exact .andI (le_congr (.eqRefl _) (fst_congr hs_c).eqSymm hle_new)
      ((rem_congr_both hr_c (.eqRefl _)).eqTrans hrem_new)
  · have hst := selectRectIter_succ_out (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := tc) hout.andE₁
    let u_tc := restrictRectCoordIter F G p N s zF zG a b wv tc
    let d_s := fstT (selectRectIter F G p N s zF zG a b tc)
    let d_t := fstT (twoFlagBasisIter F G p N s zF zG tc)
    let cw := cellWidth F G p N zF zG (quo tc s) (rem tc s)
    let sl := rem (quo wv (pw p d_t)) (pw p cw)
    have hsel := (sel_congr_cond hout.andE₂).eqTrans (sel_zero (vertical p d_s cw one u_tc sl) u_tc)
    exact .andI (le_congr (.eqRefl _) (fst_congr (hs_c.eqTrans hst)).eqSymm ih.andE₁)
      ((rem_congr_both (hr_c.eqTrans (hrt.eqTrans hsel)) (.eqRefl _)).eqTrans ih.andE₂)

private theorem restrictRectCoordIter_prefix {F G : PTm 2} {p N r s zF zG a b wv t₁ t₂ : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (h12 : Γ ⊢[PRAAx] le t₁ t₂) (_h2 : Γ ⊢[PRAAx] le t₂ (r * s)) :
    let ds₁ := fstT (selectRectIter F G p N s zF zG a b t₁)
    Γ ⊢[PRAAx] rem (restrictRectCoordIter F G p N s zF zG a b wv t₂) (pw p ds₁) ≐
      restrictRectCoordIter F G p N s zF zG a b wv t₁ := by
  have hall_k : ∀ (k : PTm n), Γ ⊢[PRAAx]
      le (fstT (selectRectIter F G p N s zF zG a b t₁))
        (fstT (selectRectIter F G p N s zF zG a b (t₁ + k))) ⋏
      (rem (restrictRectCoordIter F G p N s zF zG a b wv (t₁ + k))
          (pw p (fstT (selectRectIter F G p N s zF zG a b t₁))) ≐
        restrictRectCoordIter F G p N s zF zG a b wv t₁) := fun k => by
    ipra_induct k using [subst_le, subst_add, subst_selectRectIter, subst_restrictRectCoordIter,
      subst_fstT, subst_rem_local, subst_pw_local]
    · have hd0 := fst_congr (selectRectIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (add_zero t₁))
      have hr0 := restrictRectCoordIter_congr (Γ := Γ) (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) (add_zero t₁)
      have hlt := lt_congr (.eqRefl _) (size_vec_eq_pw p _)
        (restrictRectCoordIter_lt (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) (t := t₁) h1)
      exact .andI (le_congr (.eqRefl _) hd0.eqSymm (le_refl _))
        ((rem_congr_both hr0 (.eqRefl _)).eqTrans (rem_of_lt (pw_pos_succ p _ h1) hlt))
    · ipra_step [ih] with [h1] using [subst_le, subst_add, subst_selectRectIter, subst_restrictRectCoordIter,
        subst_fstT, subst_rem_local, subst_pw_local]
      let p' := Syn.shift p; let N' := Syn.shift N; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
      let wv' := Syn.shift wv; let t₁' := Syn.shift t₁; let k' : PTm (n + 1) := var 0
      let tc := t₁' + k'
      exact restrictRectCoordIter_prefix_step (F := F) (G := G) (p := p') (N := N') (s := s')
        (zF := zF') (zG := zG') (a := a') (b := b') (wv := wv') (t₁ := t₁') (k := k') h1 ih
  have hres := (hall_k (monus t₂ t₁)).andE₂
  have hr_eq := restrictRectCoordIter_congr (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv)
    (eq_add_of_le h12)
  exact (rem_congr_both hr_eq (.eqRefl _)).eqTrans hres

private def rectOuterZero (F G : PTm 2) (p N r s zF zG a b wv : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (le (Syn.shift a) (quo (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s)) ⋎
      le (Syn.shift b) (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
          (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s))) ⟶
    entry (Syn.shift p) (Syn.shift N) (Syn.shift wv) (var 0) zero ≐ zero)

private theorem subst_rectOuterZero {k m : ℕ} (σ : Fin k → PTm m)
    (F G : PTm 2) (p N r s zF zG a b wv : PTm k) :
    Fm.subst (rectOuterZero F G p N r s zF zG a b wv) σ =
      rectOuterZero F G (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ s) (Syn.subst σ zF) (Syn.subst σ zG)
        (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ wv) := by
  have h1 (x : PTm k) :
      Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) :=
    subst_up_shift_raw σ x
  unfold rectOuterZero
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le,
    subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry,
    Syn.subst_var, ConciseIPRA.PTm.subst_zero, h1]
  rfl

private theorem cell_entries_vanish_helper {F G : PTm 2} {p N r s zF zG a b wv t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hvan : Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b wv)
    (ht : Γ ⊢[PRAAx] lt t (r * s))
    (hout : Γ ⊢[PRAAx] le a (quo t s) ⋎ le b (rem t s)) :
    Γ ⊢[PRAAx] rem (quo wv (pw p (fstT (twoFlagBasisIter F G p N s zF zG t))))
      (pw p (cellWidth F G p N zF zG (quo t s) (rem t s))) ≐ zero := by
  refine slice_zero_of_entries_zero (N := N) h1 ?_
  ipra_enter [hj] with [hp, hF, hG, hvan, ht, hout]
    using [subst_cellWidth, subst_entry, subst_add, subst_twoFlagBasisIter, subst_fstT, subst_rectOuterZero]
  let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
  let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
  let wv' := Syn.shift wv; let t' := Syn.shift t; let j : PTm (n + 1) := var 0
  let d_t := fstT (twoFlagBasisIter F G p' N' s' zF' zG' t')
  have h_lt_sum := le_congr (add_succ d_t j) (.eqRefl _) (add_le_add_left d_t hj)
  have hc_lt_dt1 := lt_congr (.eqRefl (d_t + j))
    ((fst_congr (twoFlagBasisIter_succ F G p' N' s' zF' zG' t')).eqTrans (fst_pair _ _)).eqSymm
    h_lt_sum
  have hidx_eq := colCellIdx_eq_of_interval hp hF hG ht (le_add_right d_t j) hc_lt_dt1
  have hd_N := (twoFlagBasis_spec hp hF hG).andE₁
  have hpref_top := twoFlagBasisIter_prefix hp hF hG ht (le_refl (r' * s'))
  have hc_lt_N := lt_of_lt_of_le hc_lt_dt1 (le_congr (.eqRefl _) hd_N hpref_top.andE₁)
  have hout_c : _ ⊢[PRAAx]
      le a' (quo (colCellIdx F G p' N' r' s' zF' zG' (d_t + j)) s') ⋎
      le b' (rem (colCellIdx F G p' N' r' s' zF' zG' (d_t + j)) s') :=
    .orE hout
      (.orI₁ (le_congr (.eqRefl a') (quo_congr_both hidx_eq.wk.eqSymm (.eqRefl s')) Prf.hyp0))
      (.orI₂ (le_congr (.eqRefl b') (rem_congr_both hidx_eq.wk.eqSymm (.eqRefl s')) Prf.hyp0))
  unfold rectOuterZero at hvan
  have hq := Prf.allE (d_t + j) hvan
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_quo_local,
    subst_rem_local, subst_colCellIdx, subst_entry, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hq
  exact (hq.impE hc_lt_N).impE hout_c

private theorem restrictRect_embed_step {F G : PTm 2} {p N r s zF zG a b u t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (ht_lt : Γ ⊢[PRAAx] lt t (r * s))
    (hprev : Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b (embedRectCoord F G p N r s zF zG a b u) t ≐
      rem u (pw p (fstT (selectRectIter F G p N s zF zG a b t)))) :
    Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b (embedRectCoord F G p N r s zF zG a b u) (succ t) ≐
      rem u (pw p (fstT (selectRectIter F G p N s zF zG a b (succ t)))) := by
  let wv := embedRectCoord F G p N r s zF zG a b u
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let cw := cellWidth F G p N zF zG (quo t s) (rem t s)
  let u_t := restrictRectCoordIter F G p N s zF zG a b wv t
  let sl_wv := rem (quo wv (pw p d_t)) (pw p cw)
  let sl_u := rem (quo u (pw p d_s)) (pw p cw)
  have hrt := restrictRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b wv t
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout] with [h1, ht_lt, hprev, hrt]
  · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hin.andE₁ hin.andE₂.andE₁
    have hds_next := (fst_congr hst).eqTrans (fst_pair (d_s + cw) _)
    have hdt_next := (fst_congr (twoFlagBasisIter_succ (Γ := (lt (quo t s) a ⋏ lt (rem t s) b ⋏ (inRect a b (quo t s) (rem t s) ≐ one)) :: Γ) F G p N s zF zG t)).eqTrans (fst_pair (d_t + cw) _)
    have hpref := embedRectCoordIter_prefix (F := F) (G := G) (p := p) (N := N) (r := r) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (u := u) h1 ht_lt (le_refl (r * s))
    have hvt1 := embedRectCoordIter_succ (Γ := (lt (quo t s) a ⋏ lt (rem t s) b ⋏ (inRect a b (quo t s) (rem t s) ≐ one)) :: Γ) F G p N s zF zG a b u t
    have hsel_u := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one sl_u zero)
    have hvt_lt := lt_congr (.eqRefl _) (size_vec_eq_pw p d_t)
      (embedRectCoordIter_lt_all F G p N s zF zG a b u t h1)
    have hslice_lt := (div_mod_at (x := quo u (pw p d_s)) (pw_pos_succ p cw h1)).andE₂
    have hslice_eq := slice_of_prefix h1 hvt_lt hslice_lt
      ((rem_congr_both (.eqRefl wv) (pw_congr_exp hdt_next.eqSymm)).eqTrans
        (hpref.eqTrans (hvt1.eqTrans (vertical_congr_args (.eqRefl d_t) (.eqRefl cw) (.eqRefl _) hsel_u))))
    have hsel_r := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one (vertical p d_s cw one u_t sl_wv) u_t)
    exact (hrt.eqTrans hsel_r).eqTrans
      ((vertical_congr_args (.eqRefl d_s) (.eqRefl cw) hprev hslice_eq).eqTrans
        ((vertical_rem_pow_split h1).eqTrans (rem_congr_both (.eqRefl u) (pw_congr_exp hds_next.eqSymm))))
  · have hst := selectRectIter_succ_out (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hout.andE₁
    have hsel_r := (sel_congr_cond hout.andE₂).eqTrans (sel_zero (vertical p d_s cw one u_t sl_wv) u_t)
    exact (hrt.eqTrans hsel_r).eqTrans
      (hprev.eqTrans (rem_congr_both (.eqRefl u) (pw_congr_exp (fst_congr hst).eqSymm)))

private theorem embed_restrictRect_step {F G : PTm 2} {p N r s zF zG a b wv t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hvan : Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b wv)
    (ht_lt : Γ ⊢[PRAAx] lt t (r * s))
    (hprev : Γ ⊢[PRAAx] embedRectCoordIter F G p N s zF zG a b (restrictRectCoord F G p N r s zF zG a b wv) t ≐
      rem wv (pw p (fstT (twoFlagBasisIter F G p N s zF zG t)))) :
    Γ ⊢[PRAAx] embedRectCoordIter F G p N s zF zG a b (restrictRectCoord F G p N r s zF zG a b wv) (succ t) ≐
      rem wv (pw p (fstT (twoFlagBasisIter F G p N s zF zG (succ t)))) := by
  let u := restrictRectCoord F G p N r s zF zG a b wv
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let cw := cellWidth F G p N zF zG (quo t s) (rem t s)
  let sl_wv := rem (quo wv (pw p d_t)) (pw p cw)
  let sl_u := rem (quo u (pw p d_s)) (pw p cw)
  have hvt := embedRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b u t
  have hdt_next := (fst_congr (twoFlagBasisIter_succ (Γ := Γ) F G p N s zF zG t)).eqTrans (fst_pair (d_t + cw) _)
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout]
      with [hp, h1, hF, hG, hvan, ht_lt, hprev, hvt, hdt_next]
  · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hin.andE₁ hin.andE₂.andE₁
    have hds_next := (fst_congr hst).eqTrans (fst_pair (d_s + cw) _)
    have hpref := restrictRectCoordIter_prefix (F := F) (G := G) (p := p) (N := N) (r := r) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) h1 ht_lt (le_refl (r * s))
    have hrt1 := restrictRectCoordIter_succ (Γ := (lt (quo t s) a ⋏ lt (rem t s) b ⋏ (inRect a b (quo t s) (rem t s) ≐ one)) :: Γ) F G p N s zF zG a b wv t
    have hsel_r := (sel_congr_cond hin.andE₂.andE₂).eqTrans
      (sel_one (vertical p d_s cw one (restrictRectCoordIter F G p N s zF zG a b wv t) sl_wv)
               (restrictRectCoordIter F G p N s zF zG a b wv t))
    have hrt_lt := lt_congr (.eqRefl _) (size_vec_eq_pw p d_s)
      (restrictRectCoordIter_lt (F := F) (G := G) (p := p) (N := N) (s := s) (zF := zF) (zG := zG) (a := a) (b := b) (wv := wv) (t := t) h1)
    have hslice_lt := (div_mod_at (x := quo wv (pw p d_t)) (pw_pos_succ p cw h1)).andE₂
    have hslice_eq := slice_of_prefix h1 hrt_lt hslice_lt
      ((rem_congr_both (.eqRefl u) (pw_congr_exp hds_next.eqSymm)).eqTrans (hpref.eqTrans (hrt1.eqTrans hsel_r)))
    have hsel_v := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one sl_u zero)
    exact hvt.eqTrans
      ((vertical_congr_args (.eqRefl d_t) (.eqRefl cw) hprev (hsel_v.eqTrans hslice_eq)).eqTrans
        ((vertical_rem_pow_split h1).eqTrans (rem_congr_both (.eqRefl wv) (pw_congr_exp hdt_next.eqSymm))))
  · have hsel_v := (sel_congr_cond hout.andE₂).eqTrans (sel_zero sl_u zero)
    have hslice_zero := cell_entries_vanish_helper hp h1 hF hG hvan ht_lt hout.andE₁
    exact hvt.eqTrans
      ((vertical_congr_args (.eqRefl d_t) (.eqRefl cw) hprev (hsel_v.eqTrans hslice_zero.eqSymm)).eqTrans
        ((vertical_rem_pow_split h1).eqTrans (rem_congr_both (.eqRefl wv) (pw_congr_exp hdt_next.eqSymm))))

/-- Left- and right-inverse laws between `embedRectCoord` and `restrictRectCoord`. -/
theorem restrictRectCoord_embed_eq {F G : PTm 2} {p N r s zF zG a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    let w_rect := rectWidth F G p N r s zF zG a b
    (∀ (u : PTm n), (Γ ⊢[PRAAx] lt u (size p w_rect one)) →
      (Γ ⊢[PRAAx] restrictRectCoord F G p N r s zF zG a b (embedRectCoord F G p N r s zF zG a b u) ≐ u)) ∧
    (∀ (wv : PTm n), (Γ ⊢[PRAAx] lt wv (size p N one)) →
      (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
        (le (Syn.shift a) (quo (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s)) ⋎
          le (Syn.shift b) (rem (colCellIdx F G (Syn.shift p) (Syn.shift N) (Syn.shift r) (Syn.shift s)
              (Syn.shift zF) (Syn.shift zG) (var 0)) (Syn.shift s))) ⟶
        entry (Syn.shift p) (Syn.shift N) (Syn.shift wv) (var 0) zero ≐ zero)) →
      (Γ ⊢[PRAAx] lt (restrictRectCoord F G p N r s zF zG a b wv) (size p w_rect one) ⋏
        (embedRectCoord F G p N r s zF zG a b (restrictRectCoord F G p N r s zF zG a b wv) ≐ wv))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hd_N := (twoFlagBasis_spec hp hF hG).andE₁
  constructor
  · intro u hu
    have hall : ∀ (t : PTm n), Γ ⊢[PRAAx] le t (r * s) ⟶
        restrictRectCoordIter F G p N s zF zG a b (embedRectCoord F G p N r s zF zG a b u) t ≐
          rem u (pw p (fstT (selectRectIter F G p N s zF zG a b t))) := fun t => by
      ipra_induct t using [subst_le, subst_restrictRectCoordIter, subst_embedRectCoord,
        subst_selectRectIter, subst_fstT, subst_rem_local, subst_pw_local]
      · refine .impI ?_
        have hr0 := restrictRectCoordIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
          (embedRectCoord F G p N r s zF zG a b u)
        have hds0 := (fst_congr (selectRectIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b)).eqTrans (fst_pair zero zero)
        exact hr0.eqTrans ((rem_congr_both (.eqRefl u) ((pw_congr_exp hds0).eqTrans (pw_zero p))).eqTrans (rem_one_local u)).eqSymm
      · ipra_step [ih] with [h1]
          using [subst_le, subst_restrictRectCoordIter, subst_embedRectCoord,
            subst_selectRectIter, subst_fstT, subst_rem_local, subst_pw_local]
        refine .impI ?_
        exact restrictRect_embed_step h1.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0))
    exact ((hall (r * s)).impE (le_refl (r * s))).eqTrans
      (rem_of_lt (pw_pos_succ p _ h1) (lt_congr (.eqRefl u) (size_vec_eq_pw p _) hu))
  · intro wv hw hvan
    change Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b wv at hvan
    have hu_lt : Γ ⊢[PRAAx] lt (restrictRectCoord F G p N r s zF zG a b wv)
        (size p (rectWidth F G p N r s zF zG a b) one) :=
      restrictRectCoordIter_lt h1
    have hall : ∀ (t : PTm n), Γ ⊢[PRAAx] le t (r * s) ⟶
        embedRectCoordIter F G p N s zF zG a b (restrictRectCoord F G p N r s zF zG a b wv) t ≐
          rem wv (pw p (fstT (twoFlagBasisIter F G p N s zF zG t))) := fun t => by
      ipra_induct t using [subst_le, subst_embedRectCoordIter, subst_restrictRectCoord,
        subst_twoFlagBasisIter, subst_fstT, subst_rem_local, subst_pw_local]
      · refine .impI ?_
        have hv0 := embedRectCoordIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
          (restrictRectCoord F G p N r s zF zG a b wv)
        have hd0 := (fst_congr (twoFlagBasisIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG)).eqTrans (fst_pair zero zero)
        exact hv0.eqTrans ((rem_congr_both (.eqRefl wv) ((pw_congr_exp hd0).eqTrans (pw_zero p))).eqTrans (rem_one_local wv)).eqSymm
      · ipra_step [ih] with [hp, h1, hF, hG, hvan]
          using [subst_le, subst_embedRectCoordIter, subst_restrictRectCoord,
            subst_twoFlagBasisIter, subst_fstT, subst_rem_local, subst_pw_local, subst_rectOuterZero]
        refine .impI ?_
        exact embed_restrictRect_step hp.wk h1.wk hF.wk hG.wk hvan.wk Prf.hyp0 (ih.wk.impE (le_of_lt Prf.hyp0))
    refine .andI hu_lt ?_
    exact ((hall (r * s)).impE (le_refl (r * s))).eqTrans
      ((rem_congr_both (.eqRefl wv) (pw_congr_exp hd_N)).eqTrans
        (rem_of_lt (pw_pos_succ p N h1) (lt_congr (.eqRefl wv) (size_vec_eq_pw p N) hw)))

/-! ## Section 4 — Rectangular sub-frame spanning and coordinate vanishing -/

private def colsBody (W : PTm 2) : PTm 2 :=
  let j := var 0
  let dat := var 1
  let p := fstT dat
  let N := fstT (sndT dat)
  let M := fstT (sndT (sndT dat))
  let z := sndT (sndT (sndT dat))
  inst2 W (colVec p N M j) z

private def colsData (p N M z : PTm n) : PTm n :=
  pairT p (pairT N (pairT M z))

ipra_subst colsData

private def colsAllB (W : PTm 2) (p N d M z : PTm n) : PTm n :=
  allB (colsBody W) d (colsData p N M z)

ipra_subst colsAllB [allB, subst_colsData]

private theorem colsBody_at (W : PTm 2) (p N M z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (colsBody W) j (colsData p N M z) ≐
      inst2 W (colVec p N M j) z := by
  change Γ ⊢[PRAAx] Syn.subst ![j, colsData p N M z] (colsBody W) ≐ _
  simp only [colsBody, colsData, subst_inst2, subst_colVec,
    subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let a := pairT p (pairT N (pairT M z))
  have hp : Γ ⊢[PRAAx] fstT a ≐ p := fst_pair _ _
  have h1 : Γ ⊢[PRAAx] sndT a ≐ pairT N (pairT M z) := snd_pair _ _
  have hN : Γ ⊢[PRAAx] fstT (sndT a) ≐ N := (fst_congr h1).eqTrans (fst_pair _ _)
  have h2 : Γ ⊢[PRAAx] sndT (sndT a) ≐ pairT M z := (snd_congr h1).eqTrans (snd_pair _ _)
  have hM : Γ ⊢[PRAAx] fstT (sndT (sndT a)) ≐ M := (fst_congr h2).eqTrans (fst_pair _ _)
  have hz : Γ ⊢[PRAAx] sndT (sndT (sndT a)) ≐ z := (snd_congr h2).eqTrans (snd_pair _ _)
  have hcv : Γ ⊢[PRAAx] colVec (fstT a) (fstT (sndT a)) (fstT (sndT (sndT a))) j ≐ colVec p N M j := by
    ipra_rw [hp, hN, hM] using [subst_colVec]
  ipra_rw [hcv, hz] using [subst_inst2]

private theorem colsAllB_iff (W : PTm 2) (p N d M z : PTm n) :
    (Γ ⊢[PRAAx] colsAllB W p N d M z ≐ one) ↔
    (Γ ⊢[PRAAx] colsInSubspace W p N d M z) := by
  constructor
  · intro hall
    unfold colsInSubspace
    unfold colsAllB at hall
    ipra_enter [hj] with [hall] using [subst_lt, subst_colVec, subst_inst2]
    have h1 := all_elim (colsBody W) hall hj
    exact .impI (h1.wk.impE ((colsBody_at W _ _ _ _ _).eqTrans Prf.hyp0))
  · intro hcols
    unfold colsAllB
    refine all_intro (colsBody W) ?_
    ipra_enter [hj] with [hcols] using [subst_lt, subst_inst2, subst_colsData]
    have hmem := colsInSubspace_at hcols hj
    exact .impI (hmem.wk.impE ((colsBody_at W _ _ _ _ _).eqSymm.eqTrans Prf.hyp0))

private theorem colVec_congr_idx_local {p N M j₁ j₂ : PTm n}
    (hj : Γ ⊢[PRAAx] j₁ ≐ j₂) :
    Γ ⊢[PRAAx] colVec p N M j₁ ≐ colVec p N M j₂ := by
  ipra_rw [hj] using [subst_colVec]

private theorem colsInSubspace_horizontal_block {W : PTm 2} {p N k w M V z : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p) (hm : Γ ⊢[PRAAx] lt M (size p N k))
    (hM : Γ ⊢[PRAAx] colsInSubspace W p N k M z)
    (hV : Γ ⊢[PRAAx] colsInSubspace W p N w V z) :
    Γ ⊢[PRAAx] colsInSubspace W p N (k + w) (horizontal p N k M V) z := by
  unfold colsInSubspace
  ipra_enter [hj] with [h1, hm, hM, hV] using [subst_lt, subst_add, subst_colVec, subst_horizontal, subst_inst2]
  ipra_cases (lt_or_le (var 0) (Syn.shift k)) as [hlt, hge] with [h1, hm, hM, hV, hj]
  · have heq := colVec_horizontal_left (p := Syn.shift p) (N := Syn.shift N) (k := Syn.shift k) (M := Syn.shift M) (Syn.shift V) (var 0) h1 hlt
    have hmem := colsInSubspace_at hM hlt
    exact .impI (hmem.wk.impE ((congrInst2 W heq.eqSymm.wk (.eqRefl _)).eqTrans Prf.hyp0))
  · have hsplit := eq_add_of_le hge
    have hr_lt : _ ⊢[PRAAx] lt (monus (var 0) (Syn.shift k)) (Syn.shift w) :=
      Order.lt_of_add_lt_add_left (lt_congr hsplit (.eqRefl _) hj)
    have heq := (colVec_congr_idx_local hsplit).eqTrans (colVec_horizontal_right (p := Syn.shift p) (N := Syn.shift N) (k := Syn.shift k) (M := Syn.shift M) (Syn.shift V) (monus (var 0) (Syn.shift k)) h1 hm)
    have hmem := colsInSubspace_at hV hr_lt
    exact .impI (hmem.wk.impE ((congrInst2 W heq.eqSymm.wk (.eqRefl _)).eqTrans Prf.hyp0))

private theorem selectRectIter_cols_step {F G : PTm 2} {p N r s zF zG a b t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) (ht_lt : Γ ⊢[PRAAx] lt t (r * s))
    (hprev : Γ ⊢[PRAAx] colsInSubspace (interInd F G) p N
      (fstT (selectRectIter F G p N s zF zG a b t))
      (sndT (selectRectIter F G p N s zF zG a b t))
      (pairT (pairT a zF) (pairT b zG))) :
    Γ ⊢[PRAAx] colsInSubspace (interInd F G) p N
      (fstT (selectRectIter F G p N s zF zG a b (succ t)))
      (sndT (selectRectIter F G p N s zF zG a b (succ t)))
      (pairT (pairT a zF) (pairT b zG)) := by
  have hSt_lt := selectRectIter_lt (a := a) (b := b) hp hF hG (le_of_lt ht_lt)
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout]
      with [hp, h1, hF, hG, ha, hb, ht_lt, hprev, hSt_lt]
  · have hst := selectRectIter_succ_in (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hin.andE₁ hin.andE₂.andE₁
    have hcell := twoFlag_cell_spec hp hF hG (quo_lt_of_lt_mul ht_lt) (rem_lt_of_lt_mul ht_lt)
    let Δin := (lt (quo t s) a ⋏ lt (rem t s) b ⋏ (inRect a b (quo t s) (rem t s) ≐ one)) :: Γ
    have hsub : Δin ⊢[PRAAx] subOf (interInd F G) (interInd F G) p N
        (pairT (pairT (succ (quo t s)) zF) (pairT (succ (rem t s)) zG))
        (pairT (pairT a zF) (pairT b zG)) := by
      unfold subOf
      ipra_enter [hw, hmw] with [hF, hG, ha, hb, hin] using [subst_size, subst_inst2, subst_pairT]
      have pp := (interInd_ne_zero_iff F G _ _ _).mp hmw
      exact (interInd_ne_zero_iff F G _ _ _).mpr
        (.andI (subOf_at (isFlag_le hF hin.andE₁ ha) hw pp.andE₁)
               (subOf_at (isFlag_le hG hin.andE₂.andE₁ hb) hw pp.andE₂))
    have hV0 := hcell.andE₂.andE₂.andE₁
    have hV_cols : Δin ⊢[PRAAx] colsInSubspace (interInd F G) p N
        (cellWidth F G p N zF zG (quo t s) (rem t s))
        (cellFrame F G p N zF zG (quo t s) (rem t s))
        (pairT (pairT a zF) (pairT b zG)) := by
      unfold colsInSubspace
      ipra_enter [hj] with [h1, hsub, hV0] using [subst_colVec, subst_inst2]
      exact subOf_at hsub (colVec_lt _ _ _ _ h1) (colsInSubspace_at hV0 hj)
    have hhor := colsInSubspace_horizontal_block h1 hSt_lt hprev hV_cols
    exact colsInSubspace_congr
      ((fst_congr hst).eqTrans (fst_pair _ _)).eqSymm
      ((snd_congr hst).eqTrans (snd_pair _ _)).eqSymm hhor
  · have hst := selectRectIter_succ_out (F := F) (G := G) (p := p) (N := N) (s := s)
      (zF := zF) (zG := zG) (a := a) (b := b) (t := t) hout.andE₁
    exact colsInSubspace_congr (fst_congr hst).eqSymm (snd_congr hst).eqSymm hprev

private theorem selectRectIter_cols_in_inter {F G : PTm 2} {p N r s zF zG a b t : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) (ht : Γ ⊢[PRAAx] le t (r * s)) :
    Γ ⊢[PRAAx] colsInSubspace (interInd F G) p N
      (fstT (selectRectIter F G p N s zF zG a b t))
      (sndT (selectRectIter F G p N s zF zG a b t))
      (pairT (pairT a zF) (pairT b zG)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hall : ∀ (t₀ : PTm n), Γ ⊢[PRAAx] le t₀ (r * s) ⟶
      colsAllB (interInd F G) p N
        (fstT (selectRectIter F G p N s zF zG a b t₀))
        (sndT (selectRectIter F G p N s zF zG a b t₀))
        (pairT (pairT a zF) (pairT b zG)) ≐ one := fun t₀ => by
    ipra_induct t₀ using [subst_le, subst_colsAllB, subst_selectRectIter, subst_fstT, subst_sndT, subst_pairT]
    · refine .impI ?_
      have hs0 := selectRectIter_zero (Γ := le zero (r * s) :: Γ) F G p N s zF zG a b
      have hcols0 : (le zero (r * s) :: Γ) ⊢[PRAAx] colsInSubspace (interInd F G) p N
          (fstT (selectRectIter F G p N s zF zG a b zero))
          (sndT (selectRectIter F G p N s zF zG a b zero))
          (pairT (pairT a zF) (pairT b zG)) := by
        ipra_rw [(fst_congr hs0).eqTrans (fst_pair zero zero), (snd_congr hs0).eqTrans (snd_pair zero zero)]
          using [subst_colsInSubspace]
        exact colsInSubspace_zero (interInd F G) p N zero _
      exact (colsAllB_iff _ _ _ _ _ _).mpr hcols0
    · ipra_step [ih] with [hp, h1, hF, hG, ha, hb]
        using [subst_le, subst_colsAllB, subst_selectRectIter, subst_fstT, subst_sndT, subst_pairT]
      let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
      let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
      let t' : PTm (n + 1) := var 0
      refine .impI ?_
      let Δ := le (succ t') (r' * s') ::
        (le t' (r' * s') ⟶
          colsAllB (interInd F G) p' N'
            (fstT (selectRectIter F G p' N' s' zF' zG' a' b' t'))
            (sndT (selectRectIter F G p' N' s' zF' zG' a' b' t'))
            (pairT (pairT a' zF') (pairT b' zG')) ≐ one) ::
        List.map Fm.shift Γ
      have ht_lt : Δ ⊢[PRAAx] lt t' (r' * s') := Prf.hyp0
      have hprev := (colsAllB_iff _ _ _ _ _ _).mp (ih.wk.impE (le_of_lt ht_lt))
      exact (colsAllB_iff _ _ _ _ _ _).mpr (selectRectIter_cols_step hp.wk h1.wk hF.wk hG.wk ha.wk hb.wk ht_lt hprev)
  exact (colsAllB_iff _ _ _ _ _ _).mp ((hall t).impE ht)
where
  colsInSubspace_sub {k : ℕ} {Δ : List (Fm PTm k)} {W₁ W₂ : PTm 2} {p N d M z₁ z₂ : PTm k}
      (h1 : Δ ⊢[PRAAx] le one p)
      (hsub : Δ ⊢[PRAAx] subOf W₁ W₂ p N z₁ z₂)
      (hcols : Δ ⊢[PRAAx] colsInSubspace W₁ p N d M z₁) :
      Δ ⊢[PRAAx] colsInSubspace W₂ p N d M z₂ := by
    unfold colsInSubspace
    ipra_enter [hj] with [h1, hsub, hcols] using [subst_colVec, subst_inst2]
    exact subOf_at hsub (colVec_lt _ _ _ _ h1) (colsInSubspace_at hcols hj)

private theorem restrictRectCoord_congr_wv {F G : PTm 2} {p N r s zF zG a b w₁ w₂ : PTm n}
    (hw : Γ ⊢[PRAAx] w₁ ≐ w₂) :
    Γ ⊢[PRAAx] restrictRectCoord F G p N r s zF zG a b w₁ ≐
      restrictRectCoord F G p N r s zF zG a b w₂ := by
  ipra_rw [hw] using [subst_restrictRectCoord]

private theorem restrictRectCoordIter_zero_wv_step {F G : PTm 2} {p N s zF zG a b t : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (ih : Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b zero t ≐ zero) :
    Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b zero (succ t) ≐ zero := by
  have hrt := restrictRectCoordIter_succ (Γ := Γ) F G p N s zF zG a b zero t
  let d_s := fstT (selectRectIter F G p N s zF zG a b t)
  let d_t := fstT (twoFlagBasisIter F G p N s zF zG t)
  let cw := cellWidth F G p N zF zG (quo t s) (rem t s)
  let sl := rem (quo zero (pw p d_t)) (pw p cw)
  let u_t := restrictRectCoordIter F G p N s zF zG a b zero t
  ipra_cases (inRect_cases a b (quo t s) (rem t s)) as [hin, hout] with [h1, ih, hrt]
  · have hsel := (sel_congr_cond hin.andE₂.andE₂).eqTrans (sel_one (vertical p d_s cw one u_t sl) u_t)
    have hq0 : _ ⊢[PRAAx] sl ≐ zero :=
      (rem_congr_both (quo_zero (pw p d_t)) (.eqRefl (pw p cw))).eqTrans
        (rem_zero_left_local (pw_one_le h1 cw))
    have hv0' : _ ⊢[PRAAx] vertical p d_s cw one zero zero ≐ zero :=
      (vertical_one_eq h1 (pw_vec_pos p d_s h1) (pw_vec_pos p cw h1)).eqTrans
        ((congrAdd (zero_mul (pw p d_s)) (.eqRefl zero)).eqTrans (add_zero zero))
    exact (hrt.eqTrans hsel).eqTrans ((vertical_congr_args (.eqRefl d_s) (.eqRefl cw) ih hq0).eqTrans hv0')
  · have hsel := (sel_congr_cond hout.andE₂).eqTrans (sel_zero (vertical p d_s cw one u_t sl) u_t)
    exact (hrt.eqTrans hsel).eqTrans ih

private theorem restrictRectCoord_zero (F G : PTm 2) (p N r s zF zG a b : PTm n)
    (h1 : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] restrictRectCoord F G p N r s zF zG a b zero ≐ zero := by
  have hall : ∀ (t : PTm n), Γ ⊢[PRAAx] restrictRectCoordIter F G p N s zF zG a b zero t ≐ zero := fun t => by
    ipra_induct t using [subst_restrictRectCoordIter]
    · exact restrictRectCoordIter_zero F G p N s zF zG a b zero
    · ipra_step [ih] with [h1] using [subst_restrictRectCoordIter]
      exact restrictRectCoordIter_zero_wv_step h1 ih
  exact hall (r * s)

/-- For every rectangle `[0, a) × [0, b)` (`a ≤ r`, `b ≤ s`), `rectFrame` is a split frame of
width `D(a, b) = dim(F_a ∩ G_b)` spanning `F_a ∩ G_b`. -/
theorem twoFlag_rect_spans {F G : PTm 2} {p N r s zF zG a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) :
    let w_rect := rectWidth F G p N r s zF zG a b
    let M_rect := rectFrame F G p N r s zF zG a b
    Γ ⊢[PRAAx] lt M_rect (size p N w_rect) ⋏
      (frameTest p N w_rect M_rect ≐ one) ⋏
      spansSubspace (interInd F G) p N w_rect M_rect (pairT (pairT a zF) (pairT b zG)) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hbc := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hM_lt := selectRectIter_lt (a := a) (b := b) hp hF hG (le_refl (r * s))
  have hft : Γ ⊢[PRAAx] frameTest p N (rectWidth F G p N r s zF zG a b)
      (rectFrame F G p N r s zF zG a b) ≐ one := by
    refine frame_of_trivial_kernel hp hM_lt ?_
    ipra_enter [hu, hmul0] with [hp, h1, hF, hG, hbc]
      using [subst_size, subst_mul, subst_rectFrame, subst_rectWidth]
    let p' := Syn.shift p; let N' := Syn.shift N; let r' := Syn.shift r; let s' := Syn.shift s
    let zF' := Syn.shift zF; let zG' := Syn.shift zG; let a' := Syn.shift a; let b' := Syn.shift b
    let u : PTm (n + 1) := var 0
    have hemb := embedRectCoord_spec hp hF hG hu
    have hPu0 : _ ⊢[PRAAx] mul p' N' N' one (twoFlagBasis F G p' N' r' s' zF' zG')
        (embedRectCoord F G p' N' r' s' zF' zG' a' b' u) ≐ zero := hemb.andE₂.andE₁.eqTrans hmul0
    have hcoord := coord_eq_of_mul_basis hp.andE₁ hbc hemb.andE₁
    have hv0 : _ ⊢[PRAAx] embedRectCoord F G p' N' r' s' zF' zG' a' b' u ≐ zero :=
      hcoord.eqSymm.eqTrans
        ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p' N' N' one (.eqRefl _) hPu0).eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_zero N' N' one _ h1))
    have hret := (restrictRectCoord_embed_eq (a := a') (b := b') hp hF hG).1 u hu
    exact hret.eqSymm.eqTrans
      ((restrictRectCoord_congr_wv hv0).eqTrans
        (restrictRectCoord_zero F G p' N' r' s' zF' zG' a' b' h1))
  have hcols := selectRectIter_cols_in_inter (a := a) (b := b) hp hF hG ha hb (le_refl (r * s))
  have hI_sub := interInd_isSubspace (isFlag_subspace hF ha) (isFlag_subspace hG hb)
  have hsp_sub := spanInd_isSubspace (N := N) (k := rectWidth F G p N r s zF zG a b)
    (M := rectFrame F G p N r s zF zG a b) hp.andE₁
  have hsub : Γ ⊢[PRAAx] subOf spanInd (interInd F G) p N
      (spanData p N (rectWidth F G p N r s zF zG a b) (rectFrame F G p N r s zF zG a b))
      (pairT (pairT a zF) (pairT b zG)) := by
    unfold subOf
    ipra_enter [hv, hm] with [hp, h1, hI_sub, hM_lt, hft, hcols] using [subst_size, subst_inst2, subst_spanData]
    have hres := (spanInd_ne_zero_iff_local _ _ _ _ _).mp hm
    obtain ⟨c, hc, hmc⟩ := (inFrameSpan_iff_coord hp.andE₁ hM_lt hft hv).mp (.andI hv hres)
    have hmem := subspace_mul_mem hp.andE₁ hI_sub hM_lt hcols hc
    exact .impI (hmem.wk.impE ((congrInst2 (interInd F G) hmc.wk (.eqRefl _)).eqTrans .hyp0))
  have hsp_span : Γ ⊢[PRAAx] spansSubspace spanInd p N
      (rectWidth F G p N r s zF zG a b) (rectFrame F G p N r s zF zG a b)
      (spanData p N (rectWidth F G p N r s zF zG a b) (rectFrame F G p N r s zF zG a b)) := by
    unfold spansSubspace
    ipra_enter [hv] using [subst_size, subst_inst2, subst_inFrameSpan, subst_spanData]
    exact .andI
      (.impI (.andI hv.wk ((spanInd_ne_zero_iff_local _ _ _ _ _).mp .hyp0)))
      (.impI ((spanInd_ne_zero_iff_local _ _ _ _ _).mpr Prf.hyp0.andE₂))
  have hb_sp := subspaceBasis_spec hp hsp_sub
  have hdim_span := frame_dim_eq_of_spansSubspace hp.andE₁ hM_lt hft hsp_span
    hb_sp.andE₂.andE₁ hb_sp.andE₂.andE₂.andE₁ hb_sp.andE₂.andE₂.andE₂.andE₂
  have hdim_eq := hdim_span.eqSymm.eqTrans (selectRect_width_eq hp hF hG ha hb)
  have hrev := subspace_eq_of_subset_dim_eq hp hsp_sub hI_sub hsub hdim_eq
  refine .andI hM_lt (.andI hft ?_)
  unfold spansSubspace
  ipra_enter [hv] with [hsub, hrev, hsp_span] using [subst_size, subst_inst2, subst_inFrameSpan, subst_spanData]
  exact .andI
    (.impI ((spansSubspace_iff hsp_span.wk hv.wk).mp (subOf_at hrev.wk hv.wk .hyp0)))
    (.impI (subOf_at hsub.wk hv.wk ((spansSubspace_iff hsp_span.wk hv.wk).mpr .hyp0)))

/-- Specialization of `twoFlag_rect_spans` to the individual flag subspaces `F_a` (`b = s`)
and `G_b` (`a = r`). -/
theorem twoFlag_col_subset_spans {F G : PTm 2} {p N r s zF zG : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) :
    (∀ (a : PTm n), (Γ ⊢[PRAAx] le a r) →
      (Γ ⊢[PRAAx] spansSubspace F p N
        (rectWidth F G p N r s zF zG a s) (rectFrame F G p N r s zF zG a s) (pairT a zF))) ∧
    (∀ (b : PTm n), (Γ ⊢[PRAAx] le b s) →
      (Γ ⊢[PRAAx] spansSubspace G p N
        (rectWidth F G p N r s zF zG r b) (rectFrame F G p N r s zF zG r b) (pairT b zG))) := by
  constructor
  · intro a ha
    have hsp := (twoFlag_rect_spans hp hF hG ha (le_refl s)).andE₂.andE₂
    unfold spansSubspace
    ipra_enter [hv] with [hG, hsp] using [subst_size, subst_inst2, subst_inFrameSpan, subst_pairT]
    exact .andI
      (.impI ((spansSubspace_iff hsp.wk hv.wk).mp ((interInd_ne_zero_iff F G _ _ _).mpr (.andI .hyp0 (isFlag_top hG.wk hv.wk)))))
      (.impI (((interInd_ne_zero_iff F G _ _ _).mp ((spansSubspace_iff hsp.wk hv.wk).mpr .hyp0)).andE₁))
  · intro b hb
    have hsp := (twoFlag_rect_spans hp hF hG (le_refl r) hb).andE₂.andE₂
    unfold spansSubspace
    ipra_enter [hv] with [hF, hsp] using [subst_size, subst_inst2, subst_inFrameSpan, subst_pairT]
    exact .andI
      (.impI ((spansSubspace_iff hsp.wk hv.wk).mp ((interInd_ne_zero_iff F G _ _ _).mpr (.andI (isFlag_top hF.wk hv.wk) .hyp0))))
      (.impI (((interInd_ne_zero_iff F G _ _ _).mp ((spansSubspace_iff hsp.wk hv.wk).mpr .hyp0)).andE₂))

/-- Coordinate vanishing outside `[0, a) × [0, b)`: for any `v ∈ F_a ∩ G_b`, every coordinate
`(L * v)_c` with `i(c) ≥ a ∨ j(c) ≥ b` vanishes. -/
theorem twoFlag_rect_coord_vanish {F G : PTm 2} {p N r s zF zG a b v c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hmem : Γ ⊢[PRAAx] neg (inst2 (interInd F G) v (pairT (pairT a zF) (pairT b zG)) ≐ zero))
    (hc : Γ ⊢[PRAAx] lt c N)
    (hout : Γ ⊢[PRAAx] le a (quo (colCellIdx F G p N r s zF zG c) s) ⋎
      le b (rem (colCellIdx F G p N r s zF zG c) s)) :
    Γ ⊢[PRAAx] entry p N (mul p N N one (twoFlagBasisInv F G p N r s zF zG) v) c zero ≐ zero := by
  have hbc := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  have hrect := twoFlag_rect_spans hp hF hG ha hb
  have hin := (spansSubspace_iff hrect.andE₂.andE₂ hv).mp hmem
  obtain ⟨u, hu, hmu⟩ := (inFrameSpan_iff_coord hp.andE₁ hrect.andE₁ hrect.andE₂.andE₁ hv).mp hin
  have hemb := embedRectCoord_spec hp hF hG hu
  have hq := Prf.allE c hemb.andE₂.andE₂
  simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_quo_local,
    subst_rem_local, subst_colCellIdx, subst_entry, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] at hq
  exact coord_vanish_outside_cols hp.andE₁ hbc (embedRectCoord F G p N r s zF zG a b u)
    hemb.andE₁ (hemb.andE₂.andE₁.eqTrans hmu) c ((hq.impE hc).impE hout)

/-! ## Section 5 — Concrete two-flag joint-stabilizer equivalence -/

/-- Forward Bruhat joint-stabilizer entry vanishing over `P = twoFlagBasis`, `L = twoFlagBasisInv`:
if `A` preserves both flags `F` and `G`, then `(L * A * P)_{row, c} = 0` whenever
`i(c) < i(row) ∨ j(c) < j(row)`. -/
theorem twoFlag_concrete_joint_stabilizer_entry_zero {F G : PTm 2}
    {p N r s zF zG A row c : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hF_pres : Γ ⊢[PRAAx] preservesFlag F p N r A zF)
    (hG_pres : Γ ⊢[PRAAx] preservesFlag G p N s A zG)
    (hrow : Γ ⊢[PRAAx] lt row N) (hc : Γ ⊢[PRAAx] lt c N)
    (hlt : Γ ⊢[PRAAx]
      lt (quo (colCellIdx F G p N r s zF zG c) s) (quo (colCellIdx F G p N r s zF zG row) s) ⋎
      lt (rem (colCellIdx F G p N r s zF zG c) s) (rem (colCellIdx F G p N r s zF zG row) s)) :
    Γ ⊢[PRAAx] entry p N (conjugate p N (twoFlagBasisInv F G p N r s zF zG)
      (twoFlagBasis F G p N r s zF zG) A) row c ≐ zero := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have hcs := colCellIdx_spec hp hF hG hc
  let ic := quo (colCellIdx F G p N r s zF zG c) s
  let jc := rem (colCellIdx F G p N r s zF zG c) s
  have hic := quo_lt_of_lt_mul hcs.andE₁
  have hjc := rem_lt_of_lt_mul hcs.andE₁
  have hpair := (interInd_ne_zero_iff F G _ _ _).mp hcs.andE₂.andE₂.andE₂
  have hAF := preservesSubspace_at (preservesFlag_at hF_pres hic) (colVec_lt p N _ c h1) hpair.andE₁
  have hAG := preservesSubspace_at (preservesFlag_at hG_pres hjc) (colVec_lt p N _ c h1) hpair.andE₂
  have hAIG := (interInd_ne_zero_iff F G _ _ _).mpr (.andI hAF hAG)
  have hvan := twoFlag_rect_coord_vanish hp hF hG hic hjc (mul_lt N N one A _ h1) hAIG hrow hlt
  exact (entry_conjugate_eq h1 hrow hc).eqTrans hvan

private theorem dot_vanish_of_entry_and_vec {p N B w row : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hrow : Γ ⊢[PRAAx] lt row N)
    (hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (entry (Syn.shift p) (Syn.shift N) (Syn.shift B) (Syn.shift row) (var 0) ≐ zero) ⋎
      (entry (Syn.shift p) (Syn.shift N) (Syn.shift w) (var 0) zero ≐ zero))) :
    Γ ⊢[PRAAx] entry p N (mul p N N one B w) row zero ≐ zero := by
  have hd0 : Γ ⊢[PRAAx] dot p N N B w row zero ≐ zero := by
    unfold dot
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hc] with [h1, hpt] using [subst_entry]
    have hq := Prf.allE (var 0) hpt
    have heq_s (x : PTm n) :
        Syn.subst (Syn.inst (var 0)) (Syn.subst (Syn.up fun i => var i.succ) (Syn.subst (fun i => var i.succ) x)) =
          Syn.subst (fun i => var i.succ) x := by
      rw [subst_up_shift_raw, subst_inst_shift_raw]
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_entry,
      Syn.subst_var, Syn.inst_zero, ConciseIPRA.PTm.subst_zero, heq_s] at hq
    exact (factor_at _ _ _ _ _ _ _ _).eqTrans
      (.orE (hq.impE hc) (mul_eq_zero_of_left Prf.hyp0) (mul_eq_zero_of_right Prf.hyp0))
  exact (mul_at N B w h1 hrow (le_refl one)).eqTrans ((rem_congr_both hd0 (.eqRefl p)).eqTrans (rem_zero_left_local h1))

private def conjLowerZero (F G : PTm 2) (p N r s zF zG A : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      (lt (quo (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
          (quo (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s))) ⋎
        lt (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
          (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s)))) ⟶
      entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
        (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (twoFlagBasisInv F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)))
          (twoFlagBasis F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
            (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)))
          (Syn.shift (Syn.shift A))) (var 1) (var 0) ≐ zero))

private theorem subst_conjLowerZero {k m : ℕ} (σ : Fin k → PTm m)
    (F G : PTm 2) (p N r s zF zG A : PTm k) :
    Fm.subst (conjLowerZero F G p N r s zF zG A) σ =
      conjLowerZero F G (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ r)
        (Syn.subst σ s) (Syn.subst σ zF) (Syn.subst σ zG) (Syn.subst σ A) := by
  have h1 (x : PTm k) :
      Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) :=
    subst_up_shift_raw σ x
  have h2 (x : PTm k) :
      Syn.subst (Syn.up (Syn.up σ)) (Syn.shift (Syn.shift x)) =
        Syn.shift (Syn.shift (Syn.subst σ x)) := by
    change Syn.subst (Syn.up (Syn.up σ)) (Syn.subst (fun i => var i.succ) (Syn.shift x)) = _
    rw [subst_up_shift_raw]
    congr 1
    exact h1 x
  have hvar1 : Syn.subst (Syn.up (Syn.up σ)) (var (1 : Fin (k + 2))) = var 1 := rfl
  unfold conjLowerZero
  simp only [Fm.subst_all, Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt,
    subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry, subst_conjugate,
    subst_twoFlagBasisInv, subst_twoFlagBasis, Syn.subst_var, Syn.up_zero,
    ConciseIPRA.PTm.subst_zero, h1, h2, hvar1]

private theorem conj_entry_or_vec_zero {F G : PTm 2} {p N r s zF zG A a b w row c : PTm n}
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (hvan : Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b w)
    (hrow : Γ ⊢[PRAAx] lt row N)
    (hout : Γ ⊢[PRAAx] le a (quo (colCellIdx F G p N r s zF zG row) s) ⋎
      le b (rem (colCellIdx F G p N r s zF zG row) s))
    (hc : Γ ⊢[PRAAx] lt c N) :
    Γ ⊢[PRAAx]
      (entry p N (conjugate p N (twoFlagBasisInv F G p N r s zF zG)
        (twoFlagBasis F G p N r s zF zG) A) row c ≐ zero) ⋎
      (entry p N w c zero ≐ zero) := by
  let ic := quo (colCellIdx F G p N r s zF zG c) s
  let jc := rem (colCellIdx F G p N r s zF zG c) s
  ipra_cases (inRect_cases a b ic jc) as [hin_c, hout_c] with [hzero, hvan, hrow, hout, hc]
  · have hlt_pair : _ ⊢[PRAAx]
        lt ic (quo (colCellIdx F G p N r s zF zG row) s) ⋎
        lt jc (rem (colCellIdx F G p N r s zF zG row) s) :=
      .orE hout
        (.orI₁ (lt_of_lt_of_le hin_c.andE₁.wk Prf.hyp0))
        (.orI₂ (lt_of_lt_of_le hin_c.andE₂.andE₁.wk Prf.hyp0))
    unfold conjLowerZero at hzero
    have heq_inst {k : ℕ} (t : PTm k) (x : PTm k) :
        Syn.subst (Syn.inst t) (Syn.shift x) = x :=
      subst_inst_shift_raw t x
    have heq_up_inst {k : ℕ} (t : PTm k) (x : PTm k) :
        Syn.subst (Syn.up (Syn.inst t)) (Syn.shift (Syn.shift x)) = Syn.shift x := by
      change Syn.subst (Syn.up (Syn.inst t)) (Syn.subst (fun i => var i.succ) (Syn.shift x)) = _
      rw [subst_up_shift_raw]
      congr 1
      exact subst_inst_shift_raw t x
    have hvar1 {k : ℕ} (t : PTm k) :
        Syn.subst (Syn.up (Syn.inst t)) (var (1 : Fin (k + 2))) = Syn.shift t := rfl
    have hq1 := Prf.allE row hzero
    simp only [Fm.subst_imp, Fm.subst_all, Fm.subst_or, Fm.subst_eq, subst_lt, subst_quo_local,
      subst_rem_local, subst_colCellIdx, subst_entry, subst_conjugate, subst_twoFlagBasisInv,
      subst_twoFlagBasis, Syn.subst_var, Syn.inst_zero, Syn.up_zero,
      heq_inst, heq_up_inst, hvar1, ConciseIPRA.PTm.subst_zero] at hq1
    have hq2 := Prf.allE c (hq1.impE hrow)
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_quo_local,
      subst_rem_local, subst_colCellIdx, subst_entry, subst_conjugate, subst_twoFlagBasisInv,
      subst_twoFlagBasis, Syn.subst_var, Syn.inst_zero,
      heq_inst, ConciseIPRA.PTm.subst_zero] at hq2
    exact .orI₁ ((hq2.impE hc).impE hlt_pair)
  · unfold rectOuterZero at hvan
    have heq_inst {k : ℕ} (t : PTm k) (x : PTm k) :
        Syn.subst (Syn.inst t) (Syn.shift x) = x :=
      subst_inst_shift_raw t x
    have hq := Prf.allE c hvan
    simp only [Fm.subst_imp, Fm.subst_or, Fm.subst_eq, subst_lt, subst_le, subst_quo_local,
      subst_rem_local, subst_colCellIdx, subst_entry, Syn.subst_var, Syn.inst_zero,
      heq_inst, ConciseIPRA.PTm.subst_zero] at hq
    exact .orI₂ ((hq.impE hc).impE hout_c.andE₁)

private theorem coord_outer_vanish {F G : PTm 2} {p N r s zF zG A a b w coord : PTm n}
    (h1 : Γ ⊢[PRAAx] le one p)
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (hvan : Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b w)
    (hcoord_eq : Γ ⊢[PRAAx] coord ≐ mul p N N one
      (conjugate p N (twoFlagBasisInv F G p N r s zF zG) (twoFlagBasis F G p N r s zF zG) A) w) :
    Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b coord := by
  unfold rectOuterZero
  ipra_enter [hrow, hout] with [h1, hzero, hvan, hcoord_eq]
    using [subst_lt, subst_le, subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry,
      subst_mul, subst_conjugate, subst_twoFlagBasisInv, subst_twoFlagBasis, subst_one_local,
      subst_conjLowerZero, subst_rectOuterZero]
  refine (entry_congr_mat hcoord_eq).eqTrans (dot_vanish_of_entry_and_vec h1 hrow ?_)
  ipra_enter [hc] with [hzero, hvan, hrow, hout]
    using [subst_lt, subst_le, subst_quo_local, subst_rem_local, subst_colCellIdx, subst_entry,
      subst_mul, subst_conjugate, subst_twoFlagBasisInv, subst_twoFlagBasis, subst_one_local,
      subst_conjLowerZero, subst_rectOuterZero]
  exact conj_entry_or_vec_zero hzero hvan hrow hout hc

private theorem preserves_of_conj_zero_rect_at {F G : PTm 2} {p N r s zF zG A a b v : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s)
    (hv : Γ ⊢[PRAAx] lt v (size p N one))
    (hWv : Γ ⊢[PRAAx] neg (inst2 (interInd F G) v (pairT (pairT a zF) (pairT b zG)) ≐ zero)) :
    Γ ⊢[PRAAx] neg (inst2 (interInd F G) (mul p N N one A v) (pairT (pairT a zF) (pairT b zG)) ≐ zero) := by
  have hrect := twoFlag_rect_spans hp hF hG ha hb
  have hbc := (twoFlagBasis_spec hp hF hG).andE₂.andE₁
  let P := twoFlagBasis F G p N r s zF zG
  let L := twoFlagBasisInv F G p N r s zF zG
  have hin := (spansSubspace_iff hrect.andE₂.andE₂ hv).mp hWv
  obtain ⟨u, hu, hmu⟩ := (inFrameSpan_iff_coord hp.andE₁ hrect.andE₁ hrect.andE₂.andE₁ hv).mp hin
  have hemb := embedRectCoord_spec hp hF hG hu
  let w := embedRectCoord F G p N r s zF zG a b u
  have hPw : Γ ⊢[PRAAx] mul p N N one P w ≐ v := hemb.andE₂.andE₁.eqTrans hmu
  let coord := mul p N N one L (mul p N N one A v)
  have hcoord_eq : Γ ⊢[PRAAx] coord ≐ mul p N N one (conjugate p N L P A) w := by
    have h1' := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one (.eqRefl L)
      (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one (.eqRefl A) hPw.eqSymm)
    have ha1 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one A P w h1
    have ha2 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one L (mul p N N N A P) w h1
    have ha3 := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N N L A P h1
    exact h1'.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one (.eqRefl L) ha1.eqSymm).eqTrans
        (ha2.eqSymm.eqTrans
          (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one ha3.eqSymm (.eqRefl w))))
  have hemb_van : Γ ⊢[PRAAx] rectOuterZero F G p N r s zF zG a b w := hemb.andE₂.andE₂
  have hcoord_van := coord_outer_vanish h1 hzero hemb_van hcoord_eq
  have hre := (restrictRectCoord_embed_eq (a := a) (b := b) hp hF hG).2 coord (mul_lt N N one L _ h1) hcoord_van
  have hemb2 := embedRectCoord_spec hp hF hG hre.andE₁
  have hAv_eq : Γ ⊢[PRAAx] mul p N N one A v ≐
      mul p N (rectWidth F G p N r s zF zG a b) one (rectFrame F G p N r s zF zG a b)
        (restrictRectCoord F G p N r s zF zG a b coord) := by
    have hPL := LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one
      (.eqRefl P) hre.andE₂.eqSymm
    have hmul_id := (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_assoc N N N one P L _ h1).eqSymm.eqTrans
      ((LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.mul_eq p N N one
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.basisChange_reverse hp.andE₁ hbc) (.eqRefl _)).eqTrans
        (LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.unit_mul hp.andE₁ (mul_lt N N one A v h1)))
    exact hmul_id.eqSymm.eqTrans (hPL.eqTrans hemb2.andE₂.andE₁)
  exact (spansSubspace_iff hrect.andE₂.andE₂ (mul_lt N N one A v h1)).mpr
    ((inFrameSpan_iff_coord hp.andE₁ hrect.andE₁ hrect.andE₂.andE₁ (mul_lt N N one A v h1)).mpr
      ⟨restrictRectCoord F G p N r s zF zG a b coord, hre.andE₁, hAv_eq.eqSymm⟩)

private theorem preserves_of_conj_zero_rect {F G : PTm 2} {p N r s zF zG A a b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (ha : Γ ⊢[PRAAx] le a r) (hb : Γ ⊢[PRAAx] le b s) :
    Γ ⊢[PRAAx] preservesSubspace (interInd F G) p N A (pairT (pairT a zF) (pairT b zG)) := by
  unfold preservesSubspace
  ipra_enter [hv, hWv] with [hp, h1, hF, hG, hzero, ha, hb]
    using [subst_size, subst_inst2, subst_mul, subst_pairT, subst_conjLowerZero]
  exact preserves_of_conj_zero_rect_at hp h1 hF hG hzero ha hb hv hWv

private theorem preserves_of_conj_zero_F {F G : PTm 2} {p N r s zF zG A a : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (ha : Γ ⊢[PRAAx] le a r) :
    Γ ⊢[PRAAx] preservesSubspace F p N A (pairT a zF) := by
  have hrect := preserves_of_conj_zero_rect hp h1 hF hG hzero ha (le_refl s)
  unfold preservesSubspace
  ipra_enter [hv, hFv] with [h1, hG, hrect] using [subst_size, subst_inst2, subst_mul, subst_pairT]
  have hI := (interInd_ne_zero_iff F G _ _ _).mpr (.andI hFv (isFlag_top hG hv))
  exact ((interInd_ne_zero_iff F G _ _ _).mp (preservesSubspace_at hrect hv hI)).andE₁

private theorem preserves_of_conj_zero_G {F G : PTm 2} {p N r s zF zG A b : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h1 : Γ ⊢[PRAAx] le one p)
    (hF : Γ ⊢[PRAAx] isFlag F p N r zF) (hG : Γ ⊢[PRAAx] isFlag G p N s zG)
    (hzero : Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A)
    (hb : Γ ⊢[PRAAx] le b s) :
    Γ ⊢[PRAAx] preservesSubspace G p N A (pairT b zG) := by
  have hrect := preserves_of_conj_zero_rect hp h1 hF hG hzero (le_refl r) hb
  unfold preservesSubspace
  ipra_enter [hv, hGv] with [h1, hF, hrect] using [subst_size, subst_inst2, subst_mul, subst_pairT]
  have hI := (interInd_ne_zero_iff F G _ _ _).mpr (.andI (isFlag_top hF hv) hGv)
  exact ((interInd_ne_zero_iff F G _ _ _).mp (preservesSubspace_at hrect hv hI)).andE₂

/-- Full concrete two-flag joint-stabilizer equivalence over `P = twoFlagBasis`,
`L = twoFlagBasisInv`: `A < size p N N` preserves both flags `F` and `G` iff every entry
`(row, c)` of `conjugate p N L P A` with `i(c) < i(row) ∨ j(c) < j(row)` vanishes. -/
theorem twoFlag_concrete_joint_stabilizer_iff {F G : PTm 2}
    {p N r s zF zG A : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] isFlag F p N r zF)
    (hG : Γ ⊢[PRAAx] isFlag G p N s zG) (hA : Γ ⊢[PRAAx] lt A (size p N N)) :
    (Γ ⊢[PRAAx] preservesFlag F p N r A zF ⋏ preservesFlag G p N s A zG) ↔
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
        (lt (quo (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
            (quo (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s))) ⋎
          lt (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 0)) (Syn.shift (Syn.shift s)))
            (rem (colCellIdx F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)) (var 1)) (Syn.shift (Syn.shift s)))) ⟶
        entry (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
          (conjugate (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
            (twoFlagBasisInv F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)))
            (twoFlagBasis F G (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift N))
              (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
              (Syn.shift (Syn.shift zF)) (Syn.shift (Syn.shift zG)))
            (Syn.shift (Syn.shift A))) (var 1) (var 0) ≐ zero))) := by
  have h1 := le_trans Common.one_le_two hp.andE₁
  have _ := hA
  constructor
  · intro hpres
    ipra_enter [hrow, hc, hlt] with [hp, hF, hG, hpres]
      using [subst_lt, subst_quo_local, subst_rem_local, subst_colCellIdx,
        subst_entry, subst_conjugate, subst_twoFlagBasisInv, subst_twoFlagBasis]
    exact twoFlag_concrete_joint_stabilizer_entry_zero hp hF hG hpres.andE₁ hpres.andE₂ hrow hc hlt
  · intro hzero
    change Γ ⊢[PRAAx] conjLowerZero F G p N r s zF zG A at hzero
    refine .andI ?_ ?_
    · unfold preservesFlag
      ipra_enter [ha] with [hp, h1, hF, hG, hzero]
        using [subst_lt, subst_preservesSubspace, subst_pairT, subst_conjLowerZero]
      exact preserves_of_conj_zero_F hp h1 hF hG hzero ha
    · unfold preservesFlag
      ipra_enter [hb] with [hp, h1, hF, hG, hzero]
        using [subst_lt, subst_preservesSubspace, subst_pairT, subst_conjLowerZero]
      exact preserves_of_conj_zero_G hp h1 hF hG hzero hb

#print axioms selectRect_width_eq
#print axioms embedRectCoord_spec
#print axioms restrictRectCoord_embed_eq
#print axioms twoFlag_rect_spans
#print axioms twoFlag_col_subset_spans
#print axioms twoFlag_rect_coord_vanish
#print axioms twoFlag_concrete_joint_stabilizer_entry_zero
#print axioms twoFlag_concrete_joint_stabilizer_iff

end LeanProofs.IPRA.Algebra.FiniteFields.TwoFlagRectangles
