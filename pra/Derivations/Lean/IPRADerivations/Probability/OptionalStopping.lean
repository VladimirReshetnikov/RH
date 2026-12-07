import IPRADerivations.Probability.Expectation
import IPRADerivations.Probability.FirstCrossing
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics

/-!
# The bounded optional stopping theorem

Packet: `probability/ipra_probability_2026-11-20`, `paper/sections/conditioning.tex`, "A finite stopping theorem":
"Let `M_j` be an integrable martingale for the first-`j`-bit filtration … Let `τ ≤ N` be a stopping rule whose
decision `{τ > j}` is a certified event depending only on the first `j` observations. … On a common finite table,
`M_τ = M_0 + Σ_{j<N} 1_{τ>j} (M_{j+1} − M_j)`. Each summand has expectation zero by the conditional identity and
past measurability. Hence `E M_τ = E M_0`."

On a finite weighted law (outcomes `t < T`, weights `w(t, x)`), a natural-valued process `M(j, t, x)` and a
stopping time `τ(t, x) ≤ N`, with `[τ > j] = ge (j + 1) τ`:

* `tele` (the finite table identity, signs moved across):
  `Σ_{j<N} [τ>j] w M_{j+1} + w M_0 = Σ_{j<N} [τ>j] w M_j + w M_τ`, by induction on `N` with the invariant at
  `min(N, τ) = N ∸ (N ∸ τ)`;
* `optional_stopping`: if for every `j < N` the martingale identity on the stopping event holds,
  `E[[τ>j] M_{j+1}] = E[[τ>j] M_j]` (what the conditional identity gives for the `F_j`-measurable `[τ > j]`), then
  `E[M_τ] = E[M_0]`, i.e. `Σ_t w_t M(τ_t, t) = Σ_t w_t M(0, t)`. The two double sums are exchanged by the finite
  Fubini theorem `fubini`.

Measurability enters only through the hypothesis; `ConditionalAveraging.cond_defining` is one way to supply it.
-/

namespace LeanProofs.IPRA.Probability.OptionalStopping

open_ipra
open LeanProofs.IPRA.Probability.Expectation (inst2_mul')
open LeanProofs.IPRA.Probability.FirstCrossing (ge ge_of_le ge_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔟" t:max => Groth.ι (IPRA.Q.mk _ t)

/-! ## Substitution helpers -/

theorem inst2_fs (f : PTm 2) (j y : PTm n) :
    inst2 (Syn.subst ![fstT (var 1), sndT (var 1)] f) j y = inst2 f (fstT y) (sndT y) := by
  simp only [inst2, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

theorem inst2_fs3 (M : PTm 3) (e : PTm 2) (j y : PTm n) :
    inst2 (Syn.subst ![e, fstT (var 1), sndT (var 1)] M) j y = inst3 M (inst2 e j y) (fstT y) (sndT y) := by
  simp only [inst2, inst3, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

theorem inst2_s3 (M : PTm 3) (e : PTm 2) (t x : PTm n) :
    inst2 (Syn.subst ![e, var 0, var 1] M) t x = inst3 M (inst2 e t x) t x := by
  simp only [inst2, inst3, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

/-- `f(i, snd y)`. -/
def lw (f : PTm 2) : PTm 2 := Syn.subst ![var 0, sndT (var 1)] f

theorem inst2_lw (f : PTm 2) (i y : PTm n) : inst2 (lw f) i y = inst2 f i (sndT y) := by
  simp only [lw, inst2, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

/-- The three-variable body `f(j, ⟨t, x⟩)` at `(t, j, x)`. -/
def lift (f : PTm 2) : PTm 3 := Syn.subst ![var 1, pairT (var 0) (var 2)] f

theorem inst3_lift (f : PTm 2) (t j x : PTm n) : inst3 (lift f) t j x = inst2 f j (pairT t x) := by
  simp only [inst3, inst2, lift, Syn.subst_subst]
  congr 1; funext k; fin_cases k <;> simp

section Stopping

variable (w τ : PTm 2) (M : PTm 3)

/-! ## The bodies -/

/-- `w_t [τ_t > j] M_{j+1}(t)` over `(j, ⟨t, x⟩)`. -/
def aR : PTm 2 :=
  Syn.subst ![fstT (var 1), sndT (var 1)] w * ge (succ (var 0)) (Syn.subst ![fstT (var 1), sndT (var 1)] τ) *
    Syn.subst ![succ (var 0), fstT (var 1), sndT (var 1)] M

/-- `w_t [τ_t > j] M_j(t)` over `(j, ⟨t, x⟩)`. -/
def bR : PTm 2 :=
  Syn.subst ![fstT (var 1), sndT (var 1)] w * ge (succ (var 0)) (Syn.subst ![fstT (var 1), sndT (var 1)] τ) *
    Syn.subst ![var 0, fstT (var 1), sndT (var 1)] M

theorem ge_fs (j y : PTm n) :
    inst2 (ge (succ (var 0)) (Syn.subst ![fstT (var 1), sndT (var 1)] τ)) j y =
      ge (succ j) (inst2 τ (fstT y) (sndT y)) := by
  rw [← inst2_fs τ j y]; simp [inst2]

theorem aR_at (j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (aR w τ M) j (pairT t x) ≐ inst2 w t x * ge (succ j) (inst2 τ t x) * inst3 M (succ j) t x := by
  rw [aR, inst2_mul', inst2_mul', inst2_fs, ge_fs, inst2_fs3]
  rw [show inst2 (succ (var 0) : PTm 2) j (pairT t x) = succ j by simp [inst2]]
  ipra_congr! with [fst_pair t x, snd_pair t x]

theorem bR_at (j t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (bR w τ M) j (pairT t x) ≐ inst2 w t x * ge (succ j) (inst2 τ t x) * inst3 M j t x := by
  rw [bR, inst2_mul', inst2_mul', inst2_fs, ge_fs, inst2_fs3]
  rw [show inst2 (var 0 : PTm 2) j (pairT t x) = j by simp [inst2]]
  ipra_congr! with [fst_pair t x, snd_pair t x]

/-! ## The finite table identity -/

/-- `min(N, τ) = N ∸ (N ∸ τ)`. -/
abbrev mN (N t : PTm n) : PTm n := monus N (monus N t)

private theorem mN_of_le {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) : Γ ⊢[PRAAx] mN a b ≐ a :=
  (congrMonus (.eqRefl a) h).eqTrans (monus_zero a)

private theorem mN_of_ge {a b : PTm n} (h : Γ ⊢[PRAAx] le b a) : Γ ⊢[PRAAx] mN a b ≐ b :=
  (congrMonus (eq_add_of_le h) (.eqRefl _)).eqTrans (add_monus _ _)

/-- The telescoping invariant at one outcome `t`. -/
abbrev SInv (t N x : PTm n) : Fm PTm n :=
  ap2 (sumF (aR w τ M)) N (pairT t x) + inst2 w t x * inst3 M zero t x ≐
    ap2 (sumF (bR w τ M)) N (pairT t x) + inst2 w t x * inst3 M (mN N (inst2 τ t x)) t x

theorem tele_base (t x : PTm n) : Γ ⊢[PRAAx] SInv w τ M t zero x := by
  ipra_lc natEq (sum_zero (Γ := Γ) (aR w τ M) (pairT t x)) - natEq (sum_zero (Γ := Γ) (bR w τ M) (pairT t x)) -
    𝔟 (inst2 w t x) * natEq (congrInst3 (Γ := Γ) M (zero_monus (monus zero (inst2 τ t x))) (.eqRefl t) (.eqRefl x))

theorem tele_step {t N x : PTm n} (ih : Γ ⊢[PRAAx] SInv w τ M t N x) : Γ ⊢[PRAAx] SInv w τ M t (succ N) x := by
  dsimp only [SInv] at ih ⊢
  ipra_cases (lt_or_le N (inst2 τ t x)) as h with [ih]
  · ipra_rw [mN_of_le (le_of_lt h)] at ih
    ipra_rw [sum_succ' (aR w τ M) N (pairT t x), sum_succ' (bR w τ M) N (pairT t x),
      aR_at w τ M N t x, bR_at w τ M N t x, ge_of_le h, mN_of_le h]
    ipra_lc natEq ih
  · have hl := (succ_monus_succ _ _).eqTrans h
    ipra_rw [mN_of_ge h] at ih
    ipra_rw [sum_succ' (aR w τ M) N (pairT t x), sum_succ' (bR w τ M) N (pairT t x),
      aR_at w τ M N t x, bR_at w τ M N t x, ge_of_lt hl, mN_of_ge (le_trans h (le_succ_self N))]
    ipra_lc natEq ih

theorem tele_all (t x : PTm n) : Γ ⊢[PRAAx] Fm.all (SInv w τ M (Syn.shift t) (var 0) (Syn.shift x)) := by
  ipra_qfind (trivial) [SInv, mN, subst_ap2, subst_pairT, subst_inst2, subst_inst3]
  · exact tele_base w τ M t x
  · exact tele_step w τ M Prf.hyp0

/-- The finite table identity `Σ_{j<N} [τ>j] w M_{j+1} + w M_0 = Σ_{j<N} [τ>j] w M_j + w M_τ` for `τ ≤ N`. -/
theorem tele {t N x : PTm n} (hτ : Γ ⊢[PRAAx] le (inst2 τ t x) N) :
    Γ ⊢[PRAAx] ap2 (sumF (aR w τ M)) N (pairT t x) + inst2 w t x * inst3 M zero t x ≐
      ap2 (sumF (bR w τ M)) N (pairT t x) + inst2 w t x * inst3 M (inst2 τ t x) t x := by
  have a : Γ ⊢[PRAAx] SInv w τ M t N x := by ipra_elim (tele_all w τ M t x) at N
  dsimp only [SInv] at a
  ipra_rw [mN_of_ge hτ] at a
  exact a

/-! ## Expectations -/

/-- `w_t M_0(t)` over `(t, x)`. -/
def wM0 : PTm 2 := w * Syn.subst ![zero, var 0, var 1] M
/-- `w_t M_{τ_t}(t)` over `(t, x)`. -/
def wMt : PTm 2 := w * Syn.subst ![τ, var 0, var 1] M

theorem row_eq (f : PTm 2) (t N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (lift f)) t (pairT N x) ≐ ap2 (sumF f) N (pairT t x) := by
  rw [inst2_oB]; ipra_pair_simp
  ipra_sum_congr
  rw [inst2_rowB, inst3_lift]; ipra_pair_simp

theorem col_eq (f : PTm 2) (j T x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (lift f)) j (pairT T x) ≐ ap2 (sumF (colB (lift f))) T (pairT j x) := by
  rw [inst2_pB]; ipra_pair_simp

/-- The summand of the martingale hypothesis: `colB (lift aR)` at `(t, ⟨j, x⟩)` is `w_t [τ_t > j] M_{j+1}(t)`. -/
theorem colA_at (t j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (lift (aR w τ M))) t (pairT j x) ≐
      inst2 w t x * ge (succ j) (inst2 τ t x) * inst3 M (succ j) t x := by
  rw [inst2_colB, inst3_lift]
  ipra_rw [fst_pair j x, snd_pair j x, aR_at]

theorem colB_at (t j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB (lift (bR w τ M))) t (pairT j x) ≐
      inst2 w t x * ge (succ j) (inst2 τ t x) * inst3 M j t x := by
  rw [inst2_colB, inst3_lift]
  ipra_rw [fst_pair j x, snd_pair j x, bR_at]

theorem lw_sum (f : PTm 2) (T N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (lw f)) T (pairT N x) ≐ ap2 (sumF f) T x := by
  ipra_sum_congr
  rw [inst2_lw]; ipra_pair_simp

theorem stop_pt {t N x : PTm n} (hτ : Γ ⊢[PRAAx] le (inst2 τ t x) N) :
    Γ ⊢[PRAAx] inst2 (addBody (oB (lift (aR w τ M))) (lw (wM0 w M))) t (pairT N x) ≐
      inst2 (addBody (oB (lift (bR w τ M))) (lw (wMt w τ M))) t (pairT N x) := by
  rw [inst2_addBody, inst2_addBody, inst2_lw, inst2_lw]
  ipra_rw [row_eq (aR w τ M) t N x, row_eq (bR w τ M) t N x, snd_pair N x]
  rw [wM0, wMt, inst2_mul', inst2_mul', inst2_s3, inst2_s3]
  simp only [inst2, ConciseIPRA.PTm.subst_zero]
  exact tele w τ M hτ

/-- The bounded optional stopping theorem: if `τ ≤ N` on every outcome and the martingale identity
`E[[τ>j] M_{j+1}] = E[[τ>j] M_j]` holds for every `j < N`, then `E[M_τ] = E[M_0]`. -/
theorem optional_stopping {T N x : PTm n}
    (hτ : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift T) ⟶ le (inst2 τ (var 0) (Syn.shift x)) (Syn.shift N)))
    (hm : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (ap2 (sumF (colB (lift (aR w τ M)))) (Syn.shift T) (pairT (var 0) (Syn.shift x)) ≐
        ap2 (sumF (colB (lift (bR w τ M)))) (Syn.shift T) (pairT (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] ap2 (sumF (wMt w τ M)) T x ≐ ap2 (sumF (wM0 w M)) T x := by
  have hS : Γ ⊢[PRAAx] ap2 (sumF (addBody (oB (lift (aR w τ M))) (lw (wM0 w M)))) T (pairT N x) ≐
      ap2 (sumF (addBody (oB (lift (bR w τ M))) (lw (wMt w τ M)))) T (pairT N x) := by
    ipra_sum_congr [ht] with [hτ]
    refine stop_pt w τ M ?_
    ipra_elim hτ at (var 0) with [ht] using [Syn.subst_subst, Syn.up_succ, Syn.subst_inst_shift]
  ipra_rw [sum_add, sum_add] at hS
  have hF : Γ ⊢[PRAAx] ap2 (sumF (oB (lift (aR w τ M)))) T (pairT N x) ≐
      ap2 (sumF (oB (lift (bR w τ M)))) T (pairT N x) := by
    ipra_rw [fubini (lift (aR w τ M)), fubini (lift (bR w τ M))]
    ipra_sum_congr [hj] with [hm]
    ipra_rw [col_eq, col_eq]
    ipra_elim hm at (var 0) with [hj] using [Syn.subst_subst, Syn.up_succ, Syn.subst_inst_shift]
  ipra_lc natEq hF - natEq hS - natEq (lw_sum (Γ := Γ) (wMt w τ M) T N x) + natEq (lw_sum (Γ := Γ) (wM0 w M) T N x)

end Stopping

end LeanProofs.IPRA.Probability.OptionalStopping
