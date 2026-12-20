import IPRADerivations.Core.EvalTactics
import IPRADerivations.Probability.ExpectationCorollaries

/-!
# Conditional cells, Bernoulli, balance point and finite Fatou

Packet: `probability/expected_value_ipra_2026-11-16` (cross-multiplied finite kernel):

* `cell_zero`, `cell_char` (`thm:cell-characterization`): for a partition map `c` and a cell `j`, with
  `M_j = ∑ w_i [c(i) = j]` and `S_j = ∑ w_i X_i [c(i) = j]`, a zero mass forces `S_j = 0`, so the cell
  value `h_j = S_j/D_j` with the positive denominator `D_j = M_j + [M_j = 0]` satisfies
  `h_j M_j = S_j`, i.e. `S_j M_j = S_j D_j`;
* `bernoulli` (`prop:bernoulli`): on two outcomes with the indicator of outcome `1`,
  `Ew(X) = w_1` and `W = w_0 + w_1`, i.e. `E[X] = p`;
* `center_mass` (`thm:center-mass`): for `c = p/q`, the torque `∑ m_i (q x_i) = ∑ m_i p` vanishes
  exactly when `q S = p M`, i.e. `c = S/M`;
* a running minimum `m(K) = min_{t ≤ K} Y(t)` (`mn_le`), and `fatou` (`lem:finite-fatou`):
  `E[min_{N ≤ n ≤ N+L} X_n] ≤ E[X_n]` for every `n` in the range.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.FiniteLaws

open_ipra
open LeanProofs.IPRA.Probability.Expectation (Ew Wt inst2_mul')
open LeanProofs.IPRA.Probability.ExpectationCorollaries (zml cst exp_scale exp_const)

variable {n : ℕ} {Γ : List (Fm PTm n)}

alias congrEqb' := Common.congrEqb

/-- `f(i, snd z)`. -/
abbrev sb (f : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] f

theorem inst2_sb (f : PTm 2) (i z : PTm n) : Syn.subst ![i, z] (sb f) = inst2 f i (sndT z) := by
  simp [inst2, sb, subst_reindex2]

/-! ## Conditional cells -/

section Cells

variable (w X c : PTm 2)

/-- `w_i [c(i) = j]`, over `0 = i`, `1 = ⟨j, x⟩`. -/
abbrev mB : PTm 2 := sb w * eqb (sb c) (fstT (var 1))
/-- `w_i X_i [c(i) = j]`. -/
abbrev sB : PTm 2 := sb w * (sb X * eqb (sb c) (fstT (var 1)))

theorem mB_at (i j x : PTm n) : Γ ⊢[PRAAx] inst2 (mB w c) i (pairT j x) ≐ inst2 w i x * eqb (inst2 c i x) j := by
  rw [inst2]
  simp [mB, sb, subst_reindex2]
  ipra_pair_simp

theorem sB_at (i j x : PTm n) : Γ ⊢[PRAAx] inst2 (sB w X c) i (pairT j x) ≐
    inst2 w i x * (inst2 X i x * eqb (inst2 c i x) j) := by
  rw [inst2]
  simp [sB, sb, subst_reindex2]
  ipra_pair_simp

/-- A cell of zero mass has zero weighted sum. -/
theorem cell_zero {N j x : PTm n} (h : Γ ⊢[PRAAx] ap2 (sumF (mB w c)) N (pairT j x) ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF (sB w X c)) N (pairT j x) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hi] with [h]
  have hm := (mB_at w c _ _ _).eqSymm.eqTrans (sum_zero_elim (mB w c) h hi)
  refine (sB_at w X c _ _ _).eqTrans ?_
  exact (congrMul (.eqRefl _) (mul_comm _ _)).eqTrans
    ((mul_assoc _ _ _).eqSymm.eqTrans (zml hm _))

/-- `thm:cell-characterization`: with `D_j = M_j + [M_j = 0] ≥ 1` and `h_j = S_j / D_j`,
`h_j M_j = S_j`, i.e. `S_j M_j = S_j D_j`. -/
theorem cell_char (N j x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (sB w X c)) N (pairT j x) * ap2 (sumF (mB w c)) N (pairT j x) ≐
      ap2 (sumF (sB w X c)) N (pairT j x) *
        (ap2 (sumF (mB w c)) N (pairT j x) + eqb (ap2 (sumF (mB w c)) N (pairT j x)) zero) := by
  refine .orE (zero_or_succ (ap2 (sumF (mB w c)) N (pairT j x))) ?_ ?_
  · ipra_branch h0
    have s0 := cell_zero w X c h0
    exact (zml s0 _).eqTrans (zml s0 _).eqSymm
  · ipra_branch hp
    have hz := eqb_zero_of_gt (Common.one_le_of_pos hp)
    exact congrMul (.eqRefl _) ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _)).eqSymm

end Cells

/-! ## Bernoulli and the balance point -/

theorem inst2_ind1 (i x : PTm n) : inst2 (eqb (var 0) one : PTm 2) i x = eqb i one := by simp [inst2]

/-- `prop:bernoulli`: on outcomes `0, 1` with `X = [i = 1]`, `Ew(X) = w_1` and `W = w_0 + w_1`. -/
theorem bernoulli (w : PTm 2) (x : PTm n) :
    Γ ⊢[PRAAx] (Ew w (eqb (var 0) one) two x ≐ inst2 w one x) ⋏ (Wt w two x ≐ inst2 w zero x + inst2 w one x) := by
  have e0 : Γ ⊢[PRAAx] eqb (zero : PTm n) one ≐ zero := eqb_of_ne (.impI (succ_ne_zero' _ Prf.hyp0.eqSymm))
  have e1 : Γ ⊢[PRAAx] eqb (one : PTm n) one ≐ one := eqb_of_eq (.eqRefl _)
  have t0 : Γ ⊢[PRAAx] inst2 (w * eqb (var 0) one) zero x ≐ zero := by
    rw [inst2_mul', inst2_ind1]; exact (congrMul (.eqRefl _) e0).eqTrans (mul_zero _)
  have t1 : Γ ⊢[PRAAx] inst2 (w * eqb (var 0) one) one x ≐ inst2 w one x := by
    rw [inst2_mul', inst2_ind1]; exact (congrMul (.eqRefl _) e1).eqTrans (Expectation.mul_one' _)
  exact .andI ((sum_two_terms _ x).eqTrans ((congrAdd t0 t1).eqTrans (zero_add _))) (sum_two_terms w x)

/-- `thm:center-mass`: for `c = p/q`, the cleared torque `∑ m_i (q x_i) − ∑ m_i p` vanishes exactly when
`q S = p M`. -/
theorem center_mass (p q : PTm 1) (m X : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ((Ew m (cst q * X) N x ≐ Ew m (cst p) N x) ⟶
        (Syn.subst ![x] q * Ew m X N x ≐ Syn.subst ![x] p * Wt m N x)) ⋏
      ((Syn.subst ![x] q * Ew m X N x ≐ Syn.subst ![x] p * Wt m N x) ⟶
        (Ew m (cst q * X) N x ≐ Ew m (cst p) N x)) := by
  have a := exp_scale (Γ := Γ) q m X N x
  have b := exp_const (Γ := Γ) p m N x
  exact .andI (.impI (a.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans b.wk)))
    (.impI (a.wk.eqTrans (Prf.hyp0.eqTrans b.wk.eqSymm)))

/-! ## Finite Fatou -/

theorem min_le_left (a b : PTm n) : Γ ⊢[PRAAx] le (monus a (monus a b)) a :=
  Common.monus_le_self a (monus a b)

theorem min_le_right (a b : PTm n) : Γ ⊢[PRAAx] le (monus a (monus a b)) b :=
  Order.monus_le_of_le_add
    (le_congr (.eqRefl _) (add_comm b (monus a b)) (Common.le_add_monus a b))

section Fatou

variable (Y : PTm 2)

/-- The running-minimum step, over `0 = k`, `1 = m(k)`, `2 = x`. -/
def mnStep : PTm 3 := monus (var 1) (monus (var 1) (Syn.subst ![succ (var 0), var 2] Y))
abbrev mnF : PR 2 := rec2 (Syn.subst ![zero, var 0] Y) (mnStep Y)
/-- `m(K, x) = min_{t ≤ K} Y(t, x)`. -/
abbrev Mn (K x : PTm n) : PTm n := ap2 (mnF Y) K x

theorem mn_zero (x : PTm n) : Γ ⊢[PRAAx] Mn Y zero x ≐ inst2 Y zero x := by
  ipra_eval [Mn, mnF]

theorem mn_succ (k x : PTm n) :
    Γ ⊢[PRAAx] Mn Y (succ k) x ≐ monus (Mn Y k x) (monus (Mn Y k x) (inst2 Y (succ k) x)) := by
  ipra_eval [Mn, mnF, mnStep]

/-- `min_{t ≤ K} Y(t) ≤ Y(t)` for `t ≤ K`. -/
theorem mn_le {K t x : PTm n} (h : Γ ⊢[PRAAx] le t K) : Γ ⊢[PRAAx] le (Mn Y K x) (inst2 Y t x) := by
  suffices Γ ⊢[PRAAx] le t K ⟶ le (Mn Y K x) (inst2 Y t x) from this.impE h
  ipra_qfind_at K with (le (Syn.shift t) (var 0) ⟶
    le (Mn Y (var 0) (Syn.shift x)) (inst2 Y (Syn.shift t) (Syn.shift x)))
    (⟨le_QF _ _, le_QF _ _⟩) [Mn]
  · ipra_enter [ht]
    have t0 := le_antisymm ht (zero_le _)
    exact le_congr (mn_zero Y _).eqSymm (congrInst2 Y t0.eqSymm (.eqRefl _)) (le_refl _)
  · refine .impI ?_
    ipra_step [ih, ht]
    refine le_congr (mn_succ Y _ _).eqSymm (.eqRefl _) ?_
    refine .orE (lt_or_eq_of_le ht) ?_ ?_
    · exact le_trans (min_le_left _ _) (ih.wk.impE (Common.le_of_lt_succ Prf.hyp0))
    · exact le_congr (.eqRefl _) (congrInst2 Y Prf.hyp0.eqSymm (.eqRefl _)) (min_le_right _ _)

end Fatou

section Fatou2

variable (w : PTm 2) (X : PTm 3)

/-- `X(N + t, i, x)`, over `0 = t`, `1 = ⟨i, ⟨N, x⟩⟩`. -/
abbrev YB : PTm 2 := Syn.subst ![fstT (sndT (var 1)) + var 0, fstT (var 1), sndT (sndT (var 1))] X
/-- `w(i, x) · min_{t ≤ L} X(N + t, i, x)`, over `0 = i`, `1 = ⟨L, ⟨N, x⟩⟩`. -/
abbrev wmB : PTm 2 := Syn.subst ![var 0, sndT (sndT (var 1))] w *
  ap2 (mnF (YB X)) (fstT (var 1)) (pairT (var 0) (sndT (var 1)))
/-- `w(i, x) X(n, i, x)`, over `0 = i`, `1 = ⟨n, x⟩`. -/
abbrev rB : PTm 2 := Syn.subst ![var 0, sndT (var 1)] w * Syn.subst ![fstT (var 1), var 0, sndT (var 1)] X

theorem YB_at (t i N x : PTm n) : Γ ⊢[PRAAx] inst2 (YB X) t (pairT i (pairT N x)) ≐ inst3 X (N + t) i x := by
  rw [inst2]
  simp [YB, subst_reindex3]
  ipra_pair_simp

theorem wmB_at (i L N x : PTm n) : Γ ⊢[PRAAx] inst2 (wmB w X) i (pairT L (pairT N x)) ≐
    inst2 w i x * Mn (YB X) L (pairT i (pairT N x)) := by
  rw [inst2]
  simp [wmB, subst_reindex2, Mn]
  ipra_pair_simp

theorem rB_at (i m x : PTm n) : Γ ⊢[PRAAx] inst2 (rB w X) i (pairT m x) ≐ inst2 w i x * inst3 X m i x := by
  rw [inst2]
  simp [rB, subst_reindex2, subst_reindex3]
  ipra_pair_simp

/-- `lem:finite-fatou`: `E[min_{N ≤ n ≤ N+L} X_n] ≤ E[X_{N+t}]` for every `t ≤ L`. -/
theorem fatou {M L N t x : PTm n} (ht : Γ ⊢[PRAAx] le t L) :
    Γ ⊢[PRAAx] le (ap2 (sumF (wmB w X)) M (pairT L (pairT N x))) (ap2 (sumF (rB w X)) M (pairT (N + t) x)) := by
  refine sum_le_params _ _ _ _ _ ?_
  ipra_enter [_hi] with [ht]
  refine le_congr (wmB_at w X _ _ _ _).eqSymm (rB_at w X _ _ _).eqSymm ?_
  exact mul_le_mul_left _ (le_congr (.eqRefl _) (YB_at X _ _ _ _) (mn_le (YB X) ht))

end Fatou2

end LeanProofs.IPRA.Probability.FiniteLaws
