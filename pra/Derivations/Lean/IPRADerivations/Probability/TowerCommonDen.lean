import IPRADerivations.Probability.FiniteLaws
import IPRADerivations.Probability.ProductReplacement

/-!
# Common denominators and the tower property

Packet: `probability/expected_value_ipra_2026-11-16`.

* `dvd_prod_term`: every factor of a product of positive factors divides it (reusable);
* `common_den` (`lem:common-den`): for rationals `a_i / b_i` (`b_i ≥ 1`) the common denominator
  `D = ∏_{i<m} b_i` and numerators `a_i (D / b_i)` present the same rationals:
  `a_i (D / b_i) · b_i = a_i D`;
* `regroup` (`thm:tower`): if `d` refines `c = q ∘ d` (with `d(i) < s`), the fine cell sums
  `S^d_j = ∑_i w_i X_i [d(i) = j]` regroup into the coarse ones:
  `∑_{j<s} [q(j) = k] S^d_j = S^c_k`. With the cell characterization `h_j M_j = S_j`
  (`FiniteLaws.cell_char`) the `c`-conditional numerator of `E[X | d]` on cell `k` is
  `∑_{q(j)=k} h_j M_j = S^c_k`, i.e. `E[E[X | d] | c] = E[X | c]` on positive-mass cells.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Probability.TowerCommonDen

open_ipra
open LeanProofs.IPRA.Probability.FiniteLaws (sB sB_at)
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' eq_of_dvd' dvd_mul')

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Common denominators -/

alias shift_inst2'' := Independence.shift_inst2

theorem subst_dvd' {m : ℕ} (σ : Fin n → PTm m) (d y : PTm n) :
    (dvd d y).subst σ = dvd (Syn.subst σ d) (Syn.subst σ y) := by
  simp [dvd]

/-- Every factor of a product of positive factors divides it: `b_i ∣ ∏_{j<M} b_j` for `i < M`, when
`b(j, x) ≥ 1` for every `j` (an open hypothesis in the fresh variable). -/
theorem dvd_prod_term (b : PTm 2) {M i x : PTm n}
    (hb : Γ.map Fm.shift ⊢[PRAAx] inst2 b (var 0) (Syn.shift x) ≐ succ (pred (inst2 b (var 0) (Syn.shift x))))
    (hi : Γ ⊢[PRAAx] lt i M) : Γ ⊢[PRAAx] dvd (inst2 b i x) (ap2 (prodF b) M x) := by
  have hp : Γ ⊢[PRAAx] inst2 b i x ≐ succ (pred (inst2 b i x)) := by
    ipra_elim (Prf.allI hb) at i
  -- Split after i, so the prefix ends in the chosen factor.
  have split := (congrAp2 (prodF b) (eq_add_of_le hi) (.eqRefl x)).eqTrans
    (prod_split_at b (succ i) _ x)
  refine (congrAp2 remF split (.eqRefl _)).eqTrans (dvd_mul' hp _ ?_)
  exact dvd_of_eq' hp (w := ap2 (prodF b) i x) ((prod_succ b i x).eqTrans (mul_comm _ _))

/-- `lem:common-den`: with `D = ∏_{j<m} b_j`, `a_i (D / b_i) · b_i = a_i D`, i.e. `a_i / b_i = a_i (D/b_i) / D`. -/
theorem common_den (a b : PTm 2) {M i x : PTm n}
    (hb : Γ.map Fm.shift ⊢[PRAAx] inst2 b (var 0) (Syn.shift x) ≐ succ (pred (inst2 b (var 0) (Syn.shift x))))
    (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] (inst2 a i x * quo (ap2 (prodF b) M x) (inst2 b i x)) * inst2 b i x ≐ inst2 a i x * ap2 (prodF b) M x := by
  have hp : Γ ⊢[PRAAx] inst2 b i x ≐ succ (pred (inst2 b i x)) := by
    ipra_elim (Prf.allI hb) at i
  have he := eq_of_dvd' hp (dvd_prod_term b hb hi)
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) ((mul_comm _ _).eqTrans he.eqSymm))

/-! ## The tower property -/

section Tower

variable (w X d q : PTm 2)

/-- `q(d(i, x), x)`. -/
abbrev qd : PTm 2 := Syn.subst ![d, var 1] q

theorem inst2_qd (i x : PTm n) : inst2 (qd d q) i x = inst2 q (inst2 d i x) x := by
  simp [inst2, qd, subst_reindex2]

/-- `[q(j, x) = k] w(i, x) X(i, x) [d(i, x) = j]`, over `0 = j`, `1 = i`, `2 = ⟨k, x⟩`. -/
abbrev tA : PTm 3 := eqb (Syn.subst ![var 0, sndT (var 2)] q) (fstT (var 2)) *
  (Syn.subst ![var 1, sndT (var 2)] w * (Syn.subst ![var 1, sndT (var 2)] X *
    eqb (Syn.subst ![var 1, sndT (var 2)] d) (var 0)))

theorem tA_at (j i k x : PTm n) : Γ ⊢[PRAAx] inst3 (tA w X d q) j i (pairT k x) ≐
    eqb (inst2 q j x) k * (inst2 w i x * (inst2 X i x * eqb (inst2 d i x) j)) := by
  rw [inst3]
  simp [tA, subst_reindex2]
  ipra_pair_simp

/-- A row: `∑_{i<N} tA(j, i) = [q(j) = k] S^d_j`. -/
theorem row_t (j N k x : PTm n) : Γ ⊢[PRAAx] inst2 (oB (tA w X d q)) j (pairT N (pairT k x)) ≐
    eqb (inst2 q j x) k * ap2 (sumF (sB w X d)) N (pairT j x) := by
  refine (oB_at _ _ _ _).eqTrans (sum_scale _ _ _ _ _ _ ?_)
  ipra_enter [_hi]
  refine (Independence.row_pt _ _ _ _).eqTrans ((tA_at w X d q _ _ _ _).eqTrans ?_)
  exact congrMul (.eqRefl _) (sB_at w X d _ _ _).eqSymm

/-- `[q(c) = k]`, over `0 = c`, `1 = ⟨k, x⟩`. -/
abbrev gB : PTm 2 := eqb (Syn.subst ![var 0, sndT (var 1)] q) (fstT (var 1))

theorem gB_at (c k x : PTm n) : Γ ⊢[PRAAx] inst2 (gB q) c (pairT k x) ≐ eqb (inst2 q c x) k := by
  rw [inst2]
  simp [gB, subst_reindex2]
  ipra_pair_simp

/-- A column: `∑_{j<s} tA(j, i) = w_i X_i [q(d(i)) = k]` when `d(i) < s`. -/
theorem col_t {i s k x : PTm n} (hd : Γ ⊢[PRAAx] lt (inst2 d i x) s) :
    Γ ⊢[PRAAx] inst2 (pB (tA w X d q)) i (pairT s (pairT k x)) ≐
      (inst2 w i x * inst2 X i x) * eqb (inst2 q (inst2 d i x) x) k := by
  refine (pB_at _ _ _ _).eqTrans ?_
  refine (sum_scale (colB (tA w X d q)) (dB (gB q)) s (inst2 w i x * inst2 X i x)
    (pairT (inst2 d i x) (pairT k x)) (pairT i (pairT k x)) ?_).eqTrans
    (congrMul (.eqRefl _) ((sum_delta (gB q) hd).eqTrans (gB_at q _ _ _)))
  ipra_enter [_hj]
  refine (Independence.col_pt _ _ _ _).eqTrans ((tA_at w X d q _ _ _ _).eqTrans ?_)
  rw [inst2_dB]
  ipra_pair_simp
  ipra_rw [gB_at]
  ipra_ring

/-- `thm:tower`, regrouping: if `d(i) < s` for all `i`, then
`∑_{j<s} [q(j) = k] S^d_j = S^c_k` for the coarse partition `c = q ∘ d` (rows by `row_t`). -/
theorem regroup {N s k x : PTm n} (hr : Γ ⊢[PRAAx] Permutation.rangeAll d s x) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (tA w X d q))) s (pairT N (pairT k x)) ≐
      ap2 (sumF (sB w X (qd d q))) N (pairT k x) := by
  refine (fubini (tA w X d q) s N (pairT k x)).eqTrans (sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  rw [shift_pairT, shift_pairT]
  have hd : (lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) ⊢[PRAAx] lt (inst2 d (var 0) (Syn.shift x)) (Syn.shift s) :=
    hr.allOpen.wk
  refine (col_t w X d q hd).eqTrans (.eqTrans ?_ (sB_at w X (qd d q) _ _ _).eqSymm)
  rw [inst2_qd]
  ipra_ring

end Tower

end LeanProofs.IPRA.Probability.TowerCommonDen
