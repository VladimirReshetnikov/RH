import IPRADerivations.Combinatorics.BinomialLegendreActivation
import IPRADerivations.Combinatorics.BinomialTwo

/-!
# Hermite Bit-Sharpening Polynomial and Multihomogeneous Window Circuits

Embedded-iPRA (`Γ ⊢[PRAAx] φ`) formalization outside `GRH/` (zero `GRH/` file imports) of
OpenAI ERH Section 16.3–16.4 (`An identity for bit multiplication` and `Evaluating windows on
vectors`, `main.tex` lines 10233–10426, Lemma `\ref{a:bit}` and Lemma `\ref{a:wcircuit}`):

1. **Section 1 — Bounded Sum Reversal & Homogeneous Hermite Bit-Sharpening Polynomial**:
   - `revBody`, `sum_rev`: reversing any bounded sum `∑_{j < N} f(N - 1 - j, x) = ∑_{j < N} f(j, x)`.
   - `hermiteLowerHomog`, `hermiteUpperHomog`, `hermiteReducedBody`, `hermiteReducedHomog`.
   - `hermiteLower_add_upper`: `L_k(X, Z) + U_k(X, Z) = (X + Z)^{2k - 1}`.
   - `hermiteUpper_eq_pow_mul_reduced`: `U_k(X, Z) = X^k · R_k(X, Z)` (divisibility by `X^k`).
   - `hermiteLower_eq_upper_swap`: `L_k(X, Z) = U_k(Z, X)` (by `sum_rev` and `binom_symm`).
   - `hermite_bezout_partition`: `X^k · R_k(X, Z) + Z^k · R_k(Z, X) = (X + Z)^{2k - 1}`.
   - `idempotent_zero_or_one`, `hermiteUpper_at_idempotent`: `M^2 = M → P_k(M) = M`.

2. **Section 2 — Coefficient `L^1` Bound `≤ 3^{2k - 1}`, Top Odd Parity, and Cubic `k = 2` Identity**:
   - `bitPolyAbsCoeff`, `bitPolyAbsBody`: exact closed form
     `|a_m| = binom (2k - 1) m · binom (m - 1) (k - 1)` for `k ≤ m < 2k`.
   - `bitPolyAbsCoeff_le_binom_two_pow` and `bitPolyAbs_sum_le_three_pow`:
     `∑_{m < 2k} |a_m| ≤ 3^{2k - 1}`.
   - `top_degree_odd_rem_two`: `(2k - 1) mod 2 = 1` (so `d_{2k - 1} = 0` in Lemma `\ref{a:bit}`).
   - `cubic_bit_sharpening_operator_identity`:
     `3 S_2 + 6 W_2 M + 2 W_3 = M + 2 S_3 + 3 W_2` (eliminating `W_1` identically).

3. **Section 3 — Slow-Displacement Exclusion & Multihomogeneous Window-Circuit Bounds**:
   - `slow_term_excluded_at_target`: `d ≤ m v_0`, `m < 2k`, `1 ≤ v_0`, `2k v_0 ≤ d` imply `⊥`.
   - `multicolor_subvector_count_upper`: `∏_{c < B_0} (η_c + 1) ≤ (r + 1)^{B_0}`.
   - `multicolor_subvector_count_lower`: `1 + ∑_{c < B_0} η_c ≤ ∏_{c < B_0} (η_c + 1)`.
   - `multicolor_binom_prod_le_pow`: `∏_{c < B_0} binom η_c ρ_c ≤ r^{∑_{c < B_0} ρ_c}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Combinatorics.HermiteBitSharpeningAndWindowCircuits

open_ipra exports
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (tBody inst2_t binomial_at)
open LeanProofs.IPRA.Combinatorics.BinomialTwo (bt bt_at binomial_two)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb)
open LeanProofs.IPRA.Combinatorics.Stirling (gle gle_of_le)
open LeanProofs.IPRA.Algebra.DividedPowers.DworkSplittingValuation (binom_symm)
open LeanProofs.IPRA.Combinatorics.BinomialLegendreActivation (binom_le_two_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem congrPw {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] pw a b ≐ pw a' b' :=
  congrAp2 powF hb ha

private theorem congrBinom' {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] binom a b ≐ binom a' b' :=
  Combinatorics.BinomialTheorem.congrBinom ha hb

private theorem subst_pw_local {k m : ℕ} (σ : Fin k → PTm m) (b e : PTm k) :
    Syn.subst σ (pw b e) = pw (Syn.subst σ b) (Syn.subst σ e) := by
  simp only [pw, subst_ap2]

private theorem subst_shift_pairT (a b : PTm n) :
    Syn.shift (pairT a b) = pairT (Syn.shift a) (Syn.shift b) := by
  simp [Syn.shift]

private theorem subst_shift_monus (a b : PTm n) :
    Syn.shift (monus a b) = monus (Syn.shift a) (Syn.shift b) := by
  simp [Syn.shift]

private theorem subst_shift_mul (a b : PTm n) :
    Syn.shift (a * b) = Syn.shift a * Syn.shift b := by
  simp [Syn.shift]

private theorem subst_shift_succ (a : PTm n) :
    Syn.shift (succ a) = succ (Syn.shift a) := by
  simp [Syn.shift]

private theorem subst_shift_one : (Syn.shift (one : PTm n) : PTm (n + 1)) = one := by
  simp [Syn.shift, one]

private theorem subst_shift_two : (Syn.shift (two : PTm n) : PTm (n + 1)) = two := by
  simp [Syn.shift, two, one]

private theorem shift_le_one {a : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift a) := by
  simpa only [le, Fm.shift, Syn.shift, one, Fm.subst_eq, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using Prf.shift h

private theorem allE_shift {φ : Fm PTm (n + 1)} (h : Γ ⊢[PRAAx] φ.all) :
    Γ.map Fm.shift ⊢[PRAAx] φ := by
  have h1 := Prf.allE (var 0) (Prf.shift h)
  have hid : (fun i : Fin (n + 1) =>
      Syn.subst (Syn.inst (var 0 : PTm (n + 1)))
        (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))) i)) =
      (var : Fin (n + 1) → PTm (n + 1)) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [Syn.up, Syn.inst]
    | succ j => simp [Syn.up, Syn.inst]
  have heq : (φ.subst (Syn.up (fun j : Fin n => (var j.succ : PTm (n + 1))))).subst
      (Syn.inst (var 0 : PTm (n + 1))) = φ := by
    rw [Fm.subst_subst, hid, Fm.subst_id]
  exact heq ▸ h1

private theorem sum_mul_const_left (c : PTm n) (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (fstT (var 1) * Syn.subst ![var 0, sndT (var 1)] f)) N (pairT c x) ≐
      c * ap2 (sumF f) N x := by
  let g : PTm 2 := fstT (var 1) * Syn.subst ![var 0, sndT (var 1)] f
  let P : Fm PTm (n + 1) :=
    ap2 (sumF g) (var 0) (pairT (Syn.shift c) (Syn.shift x)) ≐
      Syn.shift c * ap2 (sumF f) (var 0) (Syn.shift x)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [P, Fm.subst_eq, PTm.subst_mul, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (sum_zero g _).eqTrans ((congrMul (.eqRefl c) (sum_zero f x)).eqTrans (mul_zero c)).eqSymm
    · simp only [P, Fm.subst_eq, PTm.subst_mul, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] ap2 (sumF g) (var 0) (pairT (Syn.shift c) (Syn.shift x)) ≐
          Syn.shift c * ap2 (sumF f) (var 0) (Syn.shift x) := Prf.hyp1
      have hsg : Δ ⊢[PRAAx] ap2 (sumF g) (succ (var 0)) (pairT (Syn.shift c) (Syn.shift x)) ≐
          ap2 (sumF g) (var 0) (pairT (Syn.shift c) (Syn.shift x)) +
            inst2 g (var 0) (pairT (Syn.shift c) (Syn.shift x)) :=
        sum_succ (Γ := Δ) g (var 0) (pairT (Syn.shift c) (Syn.shift x))
      have hgi : Δ ⊢[PRAAx] inst2 g (var 0) (pairT (Syn.shift c) (Syn.shift x)) ≐
          Syn.shift c * inst2 f (var 0) (Syn.shift x) := by
        have hsub : inst2 g (var 0) (pairT (Syn.shift c) (Syn.shift x)) =
            fstT (pairT (Syn.shift c) (Syn.shift x)) *
              inst2 f (var 0) (sndT (pairT (Syn.shift c) (Syn.shift x))) := by
          unfold g inst2
          simp only [PTm.subst_mul]
          congr 1
          · simp
          · rw [Syn.subst_subst]
            congr 1
            funext j
            fin_cases j <;> simp
        rw [hsub]
        exact congrMul (fst_pair _ _) (congrInst2 f (.eqRefl _) (snd_pair _ _))
      have hsf : Δ ⊢[PRAAx] ap2 (sumF f) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF f) (var 0) (Syn.shift x) + inst2 f (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) f (var 0) (Syn.shift x)
      exact hsg.eqTrans ((congrAdd ih hgi).eqTrans
        ((by ipra_ring : Δ ⊢[PRAAx] _ ≐
          Syn.shift c * (ap2 (sumF f) (var 0) (Syn.shift x) + inst2 f (var 0) (Syn.shift x))).eqTrans
          (congrMul (.eqRefl _) hsf.eqSymm)))
  simpa only [P, Fm.subst_eq, PTm.subst_mul, subst_ap2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

private theorem monus_pred_eq {a b : PTm n} (h : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] monus a (succ b) ≐ monus (monus a one) b := by
  have ha : Γ ⊢[PRAAx] a ≐ succ (monus a one) :=
    (eq_add_of_le h).eqTrans ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
  exact (congrMonus ha (.eqRefl (succ b))).eqTrans (succ_monus_succ _ _)

private theorem monus_two_mul_pred {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] succ (monus (two * k) one) ≐ k + k := by
  have h1 : Γ ⊢[PRAAx] le one (two * k) := Common.one_le_mul _ _ Common.one_le_two hk
  have h2 : Γ ⊢[PRAAx] one + monus (two * k) one ≐ succ (monus (two * k) one) :=
    (succ_add zero _).eqTrans (congrSucc (zero_add _))
  exact h2.eqSymm.eqTrans ((eq_add_of_le h1).eqSymm.eqTrans (by ipra_ring))

private theorem monus_two_k_minus_one_sub_k {k j : PTm n}
    (hk : Γ ⊢[PRAAx] le one k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] monus (monus (two * k) one) (k + j) ≐ monus (monus k one) j := by
  have hs := monus_two_mul_pred hk
  have h1 : Γ ⊢[PRAAx] monus (two * k) one ≐ monus k one + k := by
    apply add_left_cancel (a := one)
    have hL : Γ ⊢[PRAAx] one + monus (two * k) one ≐ k + k :=
      ((succ_add zero _).eqTrans (congrSucc (zero_add _))).eqTrans hs
    have hR : Γ ⊢[PRAAx] one + (monus k one + k) ≐ k + k :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (one + monus k one) + k).eqTrans
        (congrAdd (eq_add_of_le hk).eqSymm (.eqRefl k))
    exact hL.eqTrans hR.eqSymm
  have hjk : Γ ⊢[PRAAx] le j (monus k one) := by
    apply le_of_add_le_add_right (c := one)
    exact le_congr ((add_succ j zero).eqTrans (congrSucc (add_zero j))).eqSymm
      ((eq_add_of_le hk).eqTrans (add_comm one (monus k one))) hj
  have heq := eq_add_of_le hjk
  have hsum : Γ ⊢[PRAAx] monus k one + k ≐ (j + k) + monus (monus k one) j :=
    (congrAdd heq (.eqRefl k)).eqTrans (by ipra_ring)
  exact (congrMonus (h1.eqTrans hsum) (add_comm k j)).eqTrans (add_monus' _ _)

/-! ## Section 1: Bounded Sum Reversal & Homogeneous Hermite Bit-Sharpening Polynomial -/

/-- Reversed summand body `f(N - 1 - j, x)` at parameter `pairT N x`. -/
def revBody (f : PTm 2) : PTm 2 :=
  Syn.subst ![monus (fstT (var 1)) (succ (var 0)), sndT (var 1)] f

private theorem inst2_revBody (f : PTm 2) (j N x : PTm n) :
    Γ ⊢[PRAAx] inst2 (revBody f) j (pairT N x) ≐ inst2 f (monus N (succ j)) x := by
  have h : inst2 (revBody f) j (pairT N x) =
      inst2 f (monus (fstT (pairT N x)) (succ j)) (sndT (pairT N x)) := by
    unfold revBody inst2
    rw [Syn.subst_subst]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [h]
  exact congrInst2 f (congrMonus (fst_pair N x) (.eqRefl _)) (snd_pair N x)

/-- Reversing the summation index of any bounded sum leaves the sum unchanged. -/
theorem sum_rev (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (revBody f)) N (pairT N x) ≐ ap2 (sumF f) N x := by
  let P : Fm PTm (n + 1) :=
    ap2 (sumF (revBody f)) (var 0) (pairT (var 0) (Syn.shift x)) ≐
      ap2 (sumF f) (var 0) (Syn.shift x)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N trivial ?_ ?_
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact (sum_zero _ _).eqTrans (sum_zero _ _).eqSymm
    · simp only [P, Fm.subst_eq, subst_ap2, subst_pairT,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          ap2 (sumF (revBody f)) (var 0) (pairT (var 0) (Syn.shift x)) ≐
            ap2 (sumF f) (var 0) (Syn.shift x) := Prf.hyp1
      have hsh := sum_shift (Γ := Δ) (revBody f) (var 0) (pairT (succ (var 0)) (Syn.shift x))
      have hhead : Δ ⊢[PRAAx]
          inst2 (revBody f) zero (pairT (succ (var 0)) (Syn.shift x)) ≐
            inst2 f (var 0) (Syn.shift x) :=
        (inst2_revBody f zero (succ (var 0)) (Syn.shift x)).eqTrans
          (congrInst2 f ((succ_monus_succ (var 0) zero).eqTrans (monus_zero _)) (.eqRefl _))
      have htail : Δ ⊢[PRAAx]
          ap2 (sumF (shiftBody (revBody f))) (var 0) (pairT (succ (var 0)) (Syn.shift x)) ≐
            ap2 (sumF (revBody f)) (var 0) (pairT (var 0) (Syn.shift x)) := by
        refine sum_congr_bounded _ _ _ _ (var 0) (.allI (.impI ?_))
        rw [inst2_shiftBody, subst_shift_pairT, subst_shift_pairT, subst_shift_succ]
        have h1 := inst2_revBody (Γ := [lt (var 0) (Syn.shift (var 0))] ++ Δ.map Fm.shift) f
          (succ (var 0)) (succ (Syn.shift (var 0))) (Syn.shift (Syn.shift x))
        have h2 := inst2_revBody (Γ := [lt (var 0) (Syn.shift (var 0))] ++ Δ.map Fm.shift) f
          (var 0) (Syn.shift (var 0)) (Syn.shift (Syn.shift x))
        exact h1.eqTrans ((congrInst2 f (succ_monus_succ _ _) (.eqRefl _)).eqTrans h2.eqSymm)
      have hs := sum_succ (Γ := Δ) f (var 0) (Syn.shift x)
      exact hsh.eqTrans ((congrAdd hhead (htail.eqTrans ih)).eqTrans
        ((add_comm _ _).eqTrans hs.eqSymm))
  simpa only [P, Fm.subst_eq, subst_ap2, subst_pairT,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- Lower half `∑_{u < k} C(2k - 1, u) X^u Z^{2k - 1 - u}`. -/
def hermiteLowerHomog (k X Z : PTm n) : PTm n :=
  ap2 (sumF bt) k (pairT (monus (two * k) one) (pairT X Z))

/-- Upper half `∑_{j < k} C(2k - 1, k + j) X^{k + j} Z^{k - 1 - j}`. -/
def hermiteUpperHomog (k X Z : PTm n) : PTm n :=
  ap2 (sumF (offB bt)) k (pairT k (pairT (monus (two * k) one) (pairT X Z)))

/-- Reduced upper-half body `C(2k - 1, k + j) X^j Z^{k - 1 - j}` at `var 1 = ⟨k, ⟨X, Z⟩⟩`. -/
def hermiteReducedBody : PTm 2 :=
  binom (monus (two * fstT (var 1)) one) (fstT (var 1) + var 0) *
    pw (fstT (sndT (var 1))) (var 0) *
    pw (sndT (sndT (var 1))) (monus (monus (fstT (var 1)) one) (var 0))

/-- Reduced cofactor `R_k(X, Z) = ∑_{j < k} C(2k - 1, k + j) X^j Z^{k - 1 - j}`. -/
def hermiteReducedHomog (k X Z : PTm n) : PTm n :=
  ap2 (sumF hermiteReducedBody) k (pairT k (pairT X Z))

private theorem inst2_hermiteReducedBody (j k X Z : PTm n) :
    Γ ⊢[PRAAx] inst2 hermiteReducedBody j (pairT k (pairT X Z)) ≐
      binom (monus (two * k) one) (k + j) * pw X j * pw Z (monus (monus k one) j) := by
  have h : inst2 hermiteReducedBody j (pairT k (pairT X Z)) =
      binom (monus (two * fstT (pairT k (pairT X Z))) one) (fstT (pairT k (pairT X Z)) + j) *
        pw (fstT (sndT (pairT k (pairT X Z)))) j *
        pw (sndT (sndT (pairT k (pairT X Z))))
          (monus (monus (fstT (pairT k (pairT X Z))) one) j) := by
    simp [hermiteReducedBody, inst2]
  rw [h]
  have fk : Γ ⊢[PRAAx] fstT (pairT k (pairT X Z)) ≐ k := fst_pair _ _
  have fX : Γ ⊢[PRAAx] fstT (sndT (pairT k (pairT X Z))) ≐ X := (snd_pair _ _).fstE
  have fZ : Γ ⊢[PRAAx] sndT (sndT (pairT k (pairT X Z))) ≐ Z := (snd_pair _ _).sndE
  exact congrMul
    (congrMul
      (congrBinom' (congrMonus (congrMul (.eqRefl two) fk) (.eqRefl one)) (congrAdd fk (.eqRefl j)))
      (congrPw fX (.eqRefl j)))
    (congrPw fZ (congrMonus (congrMonus fk (.eqRefl one)) (.eqRefl j)))

/-- Exact split of `(X + Z)^{2k - 1}` into lower and upper Hermite halves. -/
theorem hermiteLower_add_upper {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) (X Z : PTm n) :
    Γ ⊢[PRAAx] hermiteLowerHomog k X Z + hermiteUpperHomog k X Z ≐
      pw (X + Z) (monus (two * k) one) := by
  unfold hermiteLowerHomog hermiteUpperHomog
  exact (sum_split bt k k (pairT (monus (two * k) one) (pairT X Z))).eqSymm.eqTrans
    ((congrAp2 (sumF bt) (monus_two_mul_pred hk).eqSymm (.eqRefl _)).eqTrans
      (binomial_two (monus (two * k) one) X Z))

/-- Exact `X^k`-factorization: `U_k(X, Z) = X^k · R_k(X, Z)` for `1 ≤ k`. -/
theorem hermiteUpper_eq_pow_mul_reduced {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) (X Z : PTm n) :
    Γ ⊢[PRAAx] hermiteUpperHomog k X Z ≐ pw X k * hermiteReducedHomog k X Z := by
  unfold hermiteUpperHomog hermiteReducedHomog
  let body : PTm 2 := fstT (var 1) * Syn.subst ![var 0, sndT (var 1)] hermiteReducedBody
  have hfac := sum_mul_const_left (Γ := Γ) (pw X k) hermiteReducedBody k (pairT k (pairT X Z))
  refine .eqTrans ?_ hfac
  refine sum_congr_bounded _ body _ _ k (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k) := Prf.hyp0
  have hkΔ : Δ ⊢[PRAAx] le one (Syn.shift k) := (shift_le_one hk).wk
  have hL : Δ ⊢[PRAAx]
      inst2 (offB bt) (var 0) (Syn.shift (pairT k (pairT (monus (two * k) one) (pairT X Z)))) ≐
      gb (monus (two * Syn.shift k) one) (Syn.shift k + var 0) *
        pw (Syn.shift X) (Syn.shift k + var 0) *
        pw (Syn.shift Z) (monus (monus (two * Syn.shift k) one) (Syn.shift k + var 0)) := by
    simp only [subst_shift_pairT, subst_shift_monus, subst_shift_mul, subst_shift_two, subst_shift_one]
    exact (inst2_offB_pair bt (var 0) (Syn.shift k) _).eqTrans
      (bt_at (Syn.shift k + var 0) (monus (two * Syn.shift k) one) (Syn.shift X) (Syn.shift Z))
  have hle_m : Δ ⊢[PRAAx] le (Syn.shift k + var 0) (monus (two * Syn.shift k) one) := by
    have h1 : Δ ⊢[PRAAx] le (succ (Syn.shift k + var 0)) (Syn.shift k + Syn.shift k) :=
      le_congr (add_succ (Syn.shift k) (var 0)) (.eqRefl _)
        (add_le_add_left (Syn.shift k) hlt)
    exact le_of_add_le_add_right (c := one)
      (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
        ((monus_two_mul_pred hkΔ).eqSymm.eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm)
        h1)
  have hL' : Δ ⊢[PRAAx]
      gb (monus (two * Syn.shift k) one) (Syn.shift k + var 0) *
        pw (Syn.shift X) (Syn.shift k + var 0) *
        pw (Syn.shift Z) (monus (monus (two * Syn.shift k) one) (Syn.shift k + var 0)) ≐
      pw (Syn.shift X) (Syn.shift k) *
        (binom (monus (two * Syn.shift k) one) (Syn.shift k + var 0) *
          pw (Syn.shift X) (var 0) *
          pw (Syn.shift Z) (monus (monus (Syn.shift k) one) (var 0))) := by
    have hgb : Δ ⊢[PRAAx] gb (monus (two * Syn.shift k) one) (Syn.shift k + var 0) ≐
        binom (monus (two * Syn.shift k) one) (Syn.shift k + var 0) :=
      (congrMul (gle_of_le hle_m) (.eqRefl _)).eqTrans (one_mul _)
    have hpX := pw_add (Γ := Δ) (Syn.shift X) (Syn.shift k) (var 0)
    have hsub := monus_two_k_minus_one_sub_k hkΔ hlt
    exact (congrMul (congrMul hgb hpX) (congrPw (.eqRefl _) hsub)).eqTrans (by ipra_ring)
  have hR : Δ ⊢[PRAAx]
      inst2 body (var 0) (Syn.shift (pairT (pw X k) (pairT k (pairT X Z)))) ≐
      pw (Syn.shift X) (Syn.shift k) *
        (binom (monus (two * Syn.shift k) one) (Syn.shift k + var 0) *
          pw (Syn.shift X) (var 0) *
          pw (Syn.shift Z) (monus (monus (Syn.shift k) one) (var 0))) := by
    have hsub : inst2 body (var 0) (Syn.shift (pairT (pw X k) (pairT k (pairT X Z)))) =
        fstT (pairT (Syn.shift (pw X k)) (pairT (Syn.shift k) (pairT (Syn.shift X) (Syn.shift Z)))) *
          inst2 hermiteReducedBody (var 0)
            (sndT (pairT (Syn.shift (pw X k)) (pairT (Syn.shift k) (pairT (Syn.shift X) (Syn.shift Z))))) := by
      simp only [body, inst2, PTm.subst_mul, subst_shift_pairT]
      congr 1
      · simp
      · rw [Syn.subst_subst]
        congr 1
        funext j
        fin_cases j <;> simp
    rw [hsub]
    have hpw_sh : Syn.shift (pw X k) = pw (Syn.shift X) (Syn.shift k) := by simp [pw, Syn.shift]
    exact congrMul ((fst_pair _ _).eqTrans (by rw [hpw_sh]; exact .eqRefl _))
      ((congrInst2 hermiteReducedBody (.eqRefl _) (snd_pair _ _)).eqTrans
        (inst2_hermiteReducedBody _ _ _ _))
  exact hL.eqTrans (hL'.eqTrans hR.eqSymm)

/-- Symmetry between lower and upper Hermite halves: `L_k(X, Z) = U_k(Z, X)` for `1 ≤ k`. -/
theorem hermiteLower_eq_upper_swap {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) (X Z : PTm n) :
    Γ ⊢[PRAAx] hermiteLowerHomog k X Z ≐ hermiteUpperHomog k Z X := by
  unfold hermiteLowerHomog hermiteUpperHomog
  refine (sum_rev bt k (pairT (monus (two * k) one) (pairT X Z))).eqSymm.eqTrans ?_
  refine sum_congr_bounded _ _ _ _ k (.allI (.impI ?_))
  let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: Γ.map Fm.shift
  have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k) := Prf.hyp0
  have hkΔ : Δ ⊢[PRAAx] le one (Syn.shift k) := (shift_le_one hk).wk
  have hL : Δ ⊢[PRAAx]
      inst2 (revBody bt) (var 0) (Syn.shift (pairT k (pairT (monus (two * k) one) (pairT X Z)))) ≐
      gb (monus (two * Syn.shift k) one) (monus (Syn.shift k) (succ (var 0))) *
        pw (Syn.shift X) (monus (Syn.shift k) (succ (var 0))) *
        pw (Syn.shift Z) (monus (monus (two * Syn.shift k) one) (monus (Syn.shift k) (succ (var 0)))) := by
    simp only [subst_shift_pairT, subst_shift_monus, subst_shift_mul, subst_shift_two, subst_shift_one]
    exact (inst2_revBody bt (var 0) (Syn.shift k) _).eqTrans (bt_at _ _ _ _)
  have hR : Δ ⊢[PRAAx]
      inst2 (offB bt) (var 0) (Syn.shift (pairT k (pairT (monus (two * k) one) (pairT Z X)))) ≐
      gb (monus (two * Syn.shift k) one) (Syn.shift k + var 0) *
        pw (Syn.shift Z) (Syn.shift k + var 0) *
        pw (Syn.shift X) (monus (monus (two * Syn.shift k) one) (Syn.shift k + var 0)) := by
    simp only [subst_shift_pairT, subst_shift_monus, subst_shift_mul, subst_shift_two, subst_shift_one]
    exact (inst2_offB_pair bt (var 0) (Syn.shift k) _).eqTrans (bt_at _ _ _ _)
  have hsub1 : Δ ⊢[PRAAx] monus (Syn.shift k) (succ (var 0)) ≐
      monus (monus (Syn.shift k) one) (var 0) :=
    monus_pred_eq hkΔ
  have hsub2 : Δ ⊢[PRAAx] monus (monus (two * Syn.shift k) one) (Syn.shift k + var 0) ≐
      monus (monus (Syn.shift k) one) (var 0) :=
    monus_two_k_minus_one_sub_k hkΔ hlt
  have hle_R : Δ ⊢[PRAAx] le (Syn.shift k + var 0) (monus (two * Syn.shift k) one) := by
    have h1 : Δ ⊢[PRAAx] le (succ (Syn.shift k + var 0)) (Syn.shift k + Syn.shift k) :=
      le_congr (add_succ (Syn.shift k) (var 0)) (.eqRefl _) (add_le_add_left _ hlt)
    exact le_of_add_le_add_right (c := one)
      (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
        ((monus_two_mul_pred hkΔ).eqSymm.eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm)
        h1)
  have hsub3 : Δ ⊢[PRAAx] monus (monus (two * Syn.shift k) one) (monus (Syn.shift k) (succ (var 0))) ≐
      Syn.shift k + var 0 := by
    have e := eq_add_of_le hle_R
    have h1 := (congrMonus e (.eqRefl (monus (Syn.shift k) (succ (var 0))))).eqTrans
      (congrMonus (congrAdd (.eqRefl (Syn.shift k + var 0)) hsub2) hsub1)
    exact h1.eqTrans (add_monus _ _)
  have hle_L : Δ ⊢[PRAAx] le (monus (Syn.shift k) (succ (var 0))) (monus (two * Syn.shift k) one) := by
    have h1 : Δ ⊢[PRAAx] le (monus (Syn.shift k) (succ (var 0))) (Syn.shift k) :=
      Common.monus_le_self _ _
    have h2 : Δ ⊢[PRAAx] le (Syn.shift k) (monus (two * Syn.shift k) one) :=
      le_of_add_le_add_right (c := one)
        (le_congr (.eqRefl _)
          ((monus_two_mul_pred hkΔ).eqSymm.eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm)
          (add_le_add_left (Syn.shift k) hkΔ))
    exact le_trans h1 h2
  have hgb_eq : Δ ⊢[PRAAx]
      gb (monus (two * Syn.shift k) one) (monus (Syn.shift k) (succ (var 0))) ≐
      gb (monus (two * Syn.shift k) one) (Syn.shift k + var 0) :=
    ((congrMul (gle_of_le hle_L) (.eqRefl _)).eqTrans (one_mul _)).eqTrans
      (((binom_symm hle_L).eqTrans (congrBinom' (.eqRefl _) hsub3)).eqTrans
        ((congrMul (gle_of_le hle_R) (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
  exact hL.eqTrans (((congrMul (congrMul hgb_eq (congrPw (.eqRefl _) (hsub1.eqTrans hsub2.eqSymm)))
    (congrPw (.eqRefl _) hsub3)).eqTrans (by ipra_ring)).eqTrans hR.eqSymm)

/-- **Homogeneous Hermite–Bézout Partition of Unity (`main.tex` Lemma `\ref{a:bit}`)**:
`X^k · R_k(X, Z) + Z^k · R_k(Z, X) = (X + Z)^{2k - 1}` for every `k ≥ 1`. -/
theorem hermite_bezout_partition {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) (X Z : PTm n) :
    Γ ⊢[PRAAx] pw X k * hermiteReducedHomog k X Z + pw Z k * hermiteReducedHomog k Z X ≐
      pw (X + Z) (monus (two * k) one) :=
  (congrAdd (hermiteUpper_eq_pow_mul_reduced hk X Z).eqSymm
    ((hermiteUpper_eq_pow_mul_reduced hk Z X).eqSymm.eqTrans
      (hermiteLower_eq_upper_swap hk X Z).eqSymm)).eqTrans
    ((add_comm _ _).eqTrans (hermiteLower_add_upper hk X Z))

/-- Every natural-number idempotent `M^2 = M` is either `0` or `1`. -/
theorem idempotent_zero_or_one {M : PTm n} (hM : Γ ⊢[PRAAx] M * M ≐ M) :
    Γ ⊢[PRAAx] (M ≐ zero) ⋎ (M ≐ one) := by
  refine .orE (zero_or_succ M) (.orI₁ Prf.hyp0) (.orI₂ ?_)
  let Δs : List (Fm PTm n) := (M ≐ succ (pred M)) :: Γ
  exact Common.mul_cancel_eq (Prf.hyp0 : Δs ⊢[PRAAx] M ≐ succ (pred M))
    (hM.wk.eqTrans (Common.mul_one_right M).eqSymm)

/-- For every idempotent `M^2 = M` and `k ≥ 1`, `P_k(M) = M`. -/
theorem hermiteUpper_at_idempotent {k M : PTm n}
    (hk : Γ ⊢[PRAAx] le one k) (hM : Γ ⊢[PRAAx] M * M ≐ M) :
    Γ ⊢[PRAAx] hermiteUpperHomog k M (monus one M) ≐ M := by
  have hkpos := Common.pos_of_one_le hk
  refine .orE (idempotent_zero_or_one hM) ?_ ?_
  · let Δ0 : List (Fm PTm n) := (M ≐ zero) :: Γ
    have hpz : Δ0 ⊢[PRAAx] pw M k ≐ zero :=
      ((congrPw Prf.hyp0 hkpos.wk).eqTrans (pw_succ zero (pred k))).eqTrans (mul_zero _)
    exact ((hermiteUpper_eq_pow_mul_reduced hk.wk M (monus one M)).eqTrans
      ((congrMul hpz (.eqRefl _)).eqTrans (zero_mul _))).eqTrans Prf.hyp0.eqSymm
  · let Δ1 : List (Fm PTm n) := (M ≐ one) :: Γ
    have hzm : Δ1 ⊢[PRAAx] monus one M ≐ zero :=
      (congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_self one)
    have hlow0 : Δ1 ⊢[PRAAx] hermiteLowerHomog k M (monus one M) ≐ zero := by
      have hpz : Δ1 ⊢[PRAAx] pw (monus one M) k ≐ zero :=
        ((congrPw hzm hkpos.wk).eqTrans (pw_succ zero (pred k))).eqTrans (mul_zero _)
      exact (hermiteLower_eq_upper_swap hk.wk M (monus one M)).eqTrans
        ((hermiteUpper_eq_pow_mul_reduced hk.wk (monus one M) M).eqTrans
          ((congrMul hpz (.eqRefl _)).eqTrans (zero_mul _)))
    have hsum : Δ1 ⊢[PRAAx] M + monus one M ≐ one :=
      (congrAdd Prf.hyp0 hzm).eqTrans (add_zero one)
    have hone_pw : Δ1 ⊢[PRAAx] pw one (monus (two * k) one) ≐ one := by
      let P : Fm PTm (n + 1) := pw one (var 0) ≐ one
      have main : Δ1 ⊢[PRAAx] P.subst (Syn.inst (monus (two * k) one)) := by
        refine qfIndUpTo (monus (two * k) one) trivial ?_ ?_
        · simp only [P, one, Fm.subst_eq, subst_ap2,
            ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
          exact pw_zero one
        · simp only [P, one, Fm.subst_eq, subst_ap2,
            ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
          refine .impI ?_
          exact (pw_succ one (var 0)).eqTrans
            ((congrMul (Prf.hyp1 : _ ⊢[PRAAx] pw one (var 0) ≐ one) (.eqRefl one)).eqTrans (one_mul one))
      simpa only [P, one, Fm.subst_eq, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main
    exact ((zero_add _).eqSymm.eqTrans
      ((congrAdd hlow0.eqSymm (.eqRefl _)).eqTrans
        (hermiteLower_add_upper hk.wk M (monus one M)))).eqTrans
      ((congrPw hsum (.eqRefl _)).eqTrans (hone_pw.eqTrans Prf.hyp0.eqSymm))

/-! ## Section 2: Coefficient `L^1` Bound `≤ 3^{2k - 1}`, Top Odd Parity, and Cubic `k = 2` Identity -/

/-- Exact magnitude `|a_m| = C(2k - 1, m) · binom (m - 1) (k - 1)` of `[X^m] P_k(X)`. -/
def bitPolyAbsCoeff (k m : PTm n) : PTm n :=
  gb (monus (two * k) one) m * binom (monus m one) (monus k one)

/-- Guarded summand body for `∑_{k ≤ m < 2k} |a_m|` (with `var 0 = m`, `var 1 = k`). -/
def bitPolyAbsBody : PTm 2 :=
  eqb (monus (var 1) (var 0)) zero *
    (gb (monus (two * var 1) one) (var 0) * binom (monus (var 0) one) (monus (var 1) one))

/-- Pointwise bound `|a_m| ≤ C(2k - 1, m) · 2^m` for `1 ≤ k ≤ m`. -/
theorem bitPolyAbsCoeff_le_binom_two_pow {k m : PTm n}
    (hk : Γ ⊢[PRAAx] le one k) (hkm : Γ ⊢[PRAAx] le k m) :
    Γ ⊢[PRAAx] le (bitPolyAbsCoeff k m) (gb (monus (two * k) one) m * pw two m) := by
  have hsub : Γ ⊢[PRAAx] le (monus k one) (monus m one) := by
    have hm : Γ ⊢[PRAAx] le one m := le_trans hk hkm
    exact le_of_add_le_add_right (c := one)
      (le_congr ((eq_add_of_le hk).eqTrans (add_comm one _))
        ((eq_add_of_le hm).eqTrans (add_comm one _)) hkm)
  have h1 := binom_le_two_pow hsub
  have h2 := pw_le_pw_exp (Γ := Γ) Common.one_le_two (Common.monus_le_self m one)
  exact mul_le_mul_left (gb (monus (two * k) one) m) (le_trans h1 h2)

/-- **`L^1` Coefficient Bound (`main.tex` Lemma `\ref{a:bit}`)**:
`∑_{m < 2k} |a_m| ≤ 3^{2k - 1}` for every `k ≥ 1`. -/
theorem bitPolyAbs_sum_le_three_pow {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (ap2 (sumF bitPolyAbsBody) (two * k) k) (pw (num 3) (monus (two * k) one)) := by
  have hbt : Γ ⊢[PRAAx] ap2 (sumF tBody) (two * k) (pairT (monus (two * k) one) two) ≐
      pw (num 3) (monus (two * k) one) := by
    have h2k_eq : Γ ⊢[PRAAx] two * k ≐ succ (monus (two * k) one) :=
      (by ipra_ring : Γ ⊢[PRAAx] two * k ≐ k + k).eqTrans (monus_two_mul_pred hk).eqSymm
    exact (congrAp2 (sumF tBody) h2k_eq (.eqRefl _)).eqTrans
      (binomial_at (monus (two * k) one) two)
  refine le_congr (.eqRefl _) hbt ?_
  let P : Fm PTm (n + 1) :=
    le (ap2 (sumF bitPolyAbsBody) (var 0) (Syn.shift k))
      (ap2 (sumF tBody) (var 0) (pairT (monus (two * Syn.shift k) one) two))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst (two * k)) := by
    refine qfIndUpTo (two * k) trivial ?_ ?_
    · simp only [P, le, two, one, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (sum_zero _ _).eqSymm (sum_zero _ _).eqSymm (le_refl zero)
    · simp only [P, le, two, one, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
        subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
        Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift (two * k)) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (two * k)) := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          le (ap2 (sumF bitPolyAbsBody) (var 0) (Syn.shift k))
            (ap2 (sumF tBody) (var 0) (pairT (monus (two * Syn.shift k) one) two)) := Prf.hyp1
      have hkΔ : Δ ⊢[PRAAx] le one (Syn.shift k) := (shift_le_one hk).wk.wk
      have hterm : Δ ⊢[PRAAx]
          le (inst2 bitPolyAbsBody (var 0) (Syn.shift k))
            (inst2 tBody (var 0) (pairT (monus (two * Syn.shift k) one) two)) := by
        have hlt' : Δ ⊢[PRAAx] le (var 0) (monus (two * Syn.shift k) one) := by
          have hs := monus_two_mul_pred hkΔ
          have h2k : Syn.shift (two * k) = two * Syn.shift k := by
            simp [Syn.shift, two, one]
          rw [h2k] at hlt
          have hkk : Δ ⊢[PRAAx] two * Syn.shift k ≐ Syn.shift k + Syn.shift k := by ipra_ring
          have hlt2 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift k + Syn.shift k) :=
            le_congr (.eqRefl _) hkk hlt
          exact le_of_add_le_add_right (c := one)
            (le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm
              (hs.eqSymm.eqTrans ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm)
              hlt2)
        have hR : Δ ⊢[PRAAx]
            inst2 tBody (var 0) (pairT (monus (two * Syn.shift k) one) two) ≐
              gb (monus (two * Syn.shift k) one) (var 0) * pw two (var 0) := by
          rw [inst2_t]
          exact congrMul
            ((congrBinom' (fst_pair _ _) (.eqRefl _)).eqTrans
              ((congrMul (gle_of_le hlt') (.eqRefl _)).eqTrans (one_mul _)).eqSymm)
            (congrPw (snd_pair _ _) (.eqRefl _))
        have hL_eq : Δ ⊢[PRAAx] inst2 bitPolyAbsBody (var 0) (Syn.shift k) ≐
            eqb (monus (Syn.shift k) (var 0)) zero * bitPolyAbsCoeff (Syn.shift k) (var 0) := by
          have hsub : inst2 bitPolyAbsBody (var 0) (Syn.shift k) =
              eqb (monus (Syn.shift k) (var 0)) zero * bitPolyAbsCoeff (Syn.shift k) (var 0) := by
            simp only [bitPolyAbsBody, bitPolyAbsCoeff, gb, gle, binom, Combinatorics.Binomial.bden,
              Analysis.Products.fact, quo, inst2, eqb, two, one, PTm.subst_mul, PTm.subst_add,
              PTm.subst_monus, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
              Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hsub]
          exact .eqRefl _
        refine .orE (le_total (Syn.shift k) (var 0)) ?_ ?_
        · let Δ1 : List (Fm PTm (n + 1)) := le (Syn.shift k) (var 0) :: Δ
          have hkv : Δ1 ⊢[PRAAx] le (Syn.shift k) (var 0) := Prf.hyp0
          have heq1 : Δ1 ⊢[PRAAx] eqb (monus (Syn.shift k) (var 0)) zero ≐ one :=
            eqb_of_eq hkv
          have hbd := bitPolyAbsCoeff_le_binom_two_pow hkΔ.wk hkv
          exact le_congr
            (hL_eq.wk.eqTrans ((congrMul heq1 (.eqRefl _)).eqTrans (one_mul _))).eqSymm
            hR.wk.eqSymm hbd
        · let Δ2 : List (Fm PTm (n + 1)) := le (var 0) (Syn.shift k) :: Δ
          refine .orE (lt_or_eq_of_le (Prf.hyp0 : Δ2 ⊢[PRAAx] le (var 0) (Syn.shift k))) ?_ ?_
          · let Δlt : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift k) :: Δ2
            have hvlt : Δlt ⊢[PRAAx] lt (var 0) (Syn.shift k) := Prf.hyp0
            have h0 : Δlt ⊢[PRAAx] eqb (monus (Syn.shift k) (var 0)) zero ≐ zero :=
              eqb_zero_of_gt (Common.one_le_monus_of_lt _ _ hvlt)
            exact le_congr (hL_eq.wk.wk.eqTrans ((congrMul h0 (.eqRefl _)).eqTrans (zero_mul _))).eqSymm
              (.eqRefl _) (zero_le _)
          · let Δeq : List (Fm PTm (n + 1)) := (var 0 ≐ Syn.shift k) :: Δ2
            have hveq : Δeq ⊢[PRAAx] var 0 ≐ Syn.shift k := Prf.hyp0
            have heq1 : Δeq ⊢[PRAAx] eqb (monus (Syn.shift k) (var 0)) zero ≐ one :=
              eqb_of_eq ((congrMonus (.eqRefl _) hveq).eqTrans (monus_self _))
            have hbd := bitPolyAbsCoeff_le_binom_two_pow hkΔ.wk.wk
              (le_congr (.eqRefl _) hveq.eqSymm (le_refl _))
            exact le_congr
              (hL_eq.wk.wk.eqTrans ((congrMul heq1 (.eqRefl _)).eqTrans (one_mul _))).eqSymm
              hR.wk.wk.eqSymm hbd
      have hsL : Δ ⊢[PRAAx] ap2 (sumF bitPolyAbsBody) (succ (var 0)) (Syn.shift k) ≐
          ap2 (sumF bitPolyAbsBody) (var 0) (Syn.shift k) +
            inst2 bitPolyAbsBody (var 0) (Syn.shift k) :=
        sum_succ (Γ := Δ) bitPolyAbsBody (var 0) (Syn.shift k)
      have hsR : Δ ⊢[PRAAx]
          ap2 (sumF tBody) (succ (var 0)) (pairT (monus (two * Syn.shift k) one) two) ≐
          ap2 (sumF tBody) (var 0) (pairT (monus (two * Syn.shift k) one) two) +
            inst2 tBody (var 0) (pairT (monus (two * Syn.shift k) one) two) :=
        sum_succ (Γ := Δ) tBody (var 0) (pairT (monus (two * Syn.shift k) one) two)
      exact le_congr hsL.eqSymm hsR.eqSymm (Common.add_le_add ih hterm)
  simpa only [P, le, two, one, Fm.subst_eq, PTm.subst_mul, PTm.subst_monus,
    subst_ap2, subst_pairT, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- Top degree `2k - 1` is odd for every `k ≥ 1`, so `d_{2k - 1} = (1 + (-1)^{2k - 1}) a_{2k - 1} = 0`
in `main.tex` Lemma `\ref{a:bit}`. -/
theorem top_degree_odd_rem_two {k : PTm n} (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] rem (monus (two * k) one) two ≐ one := by
  have heq : Γ ⊢[PRAAx] monus (two * k) one ≐ two * monus k one + one := by
    apply add_left_cancel (a := one)
    have hL : Γ ⊢[PRAAx] one + monus (two * k) one ≐ k + k :=
      ((succ_add zero _).eqTrans (congrSucc (zero_add _))).eqTrans (monus_two_mul_pred hk)
    have hR : Γ ⊢[PRAAx] one + (two * monus k one + one) ≐ k + k :=
      (by ipra_ring : Γ ⊢[PRAAx] _ ≐ (one + monus k one) + (one + monus k one)).eqTrans
        (congrAdd (eq_add_of_le hk).eqSymm (eq_add_of_le hk).eqSymm)
    exact hL.eqTrans hR.eqSymm
  exact (div_mod_unique_at (c := one) (.eqRefl two) heq (le_refl two)).andE₂

/-- Exact `k = 2` cubic bit-sharpening operator identity (`main.tex` line 10275):
with `M^2 = M`, `S_2 = M^2 + 2 W_1 M + W_2`, and `S_3 = M^3 + 3 W_1 M^2 + 3 W_2 M + W_3`,
the `W_1` term cancels identically:
`3 S_2 + 6 W_2 M + 2 W_3 = M + 2 S_3 + 3 W_2`. -/
theorem cubic_bit_sharpening_operator_identity {M W₁ W₂ W₃ S₂ S₃ : PTm n}
    (hM : Γ ⊢[PRAAx] M * M ≐ M)
    (hS₂ : Γ ⊢[PRAAx] S₂ ≐ M * M + two * W₁ * M + W₂)
    (hS₃ : Γ ⊢[PRAAx] S₃ ≐ M * M * M + num 3 * W₁ * (M * M) + num 3 * W₂ * M + W₃) :
    Γ ⊢[PRAAx] num 3 * S₂ + num 6 * W₂ * M + two * W₃ ≐ M + two * S₃ + num 3 * W₂ := by
  have hM3 : Γ ⊢[PRAAx] M * M * M ≐ M := (congrMul hM (.eqRefl M)).eqTrans hM
  have hS₂' : Γ ⊢[PRAAx] S₂ ≐ M + two * W₁ * M + W₂ :=
    hS₂.eqTrans (congrAdd (congrAdd hM (.eqRefl _)) (.eqRefl _))
  have hS₃' : Γ ⊢[PRAAx] S₃ ≐ M + num 3 * W₁ * M + num 3 * W₂ * M + W₃ :=
    hS₃.eqTrans (congrAdd (congrAdd (congrAdd hM3 (congrMul (.eqRefl _) hM)) (.eqRefl _)) (.eqRefl _))
  exact (congrAdd (congrAdd (congrMul (.eqRefl _) hS₂') (.eqRefl _)) (.eqRefl _)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] _ ≐ M + two * (M + num 3 * W₁ * M + num 3 * W₂ * M + W₃) + num 3 * W₂).eqTrans
      (congrAdd (congrAdd (.eqRefl M) (congrMul (.eqRefl two) hS₃'.eqSymm)) (.eqRefl _)))

/-! ## Section 3: Slow-Displacement Exclusion & Multihomogeneous Window-Circuit Bounds -/

/-- Any slow term with displacement `d ≤ m · v_0` and `m < 2k` cannot reach a target of
displacement `≥ 2k · v_0` (for `v_0 ≥ 1`). -/
theorem slow_term_excluded_at_target {d m k v₀ : PTm n}
    (hd : Γ ⊢[PRAAx] le d (m * v₀))
    (hm : Γ ⊢[PRAAx] lt m (two * k))
    (hv : Γ ⊢[PRAAx] le one v₀)
    (htarget : Γ ⊢[PRAAx] le (two * k * v₀) d) :
    Γ ⊢[PRAAx] Fm.bot := by
  have h1 : Γ ⊢[PRAAx] le (m * v₀ + v₀) (two * k * v₀) :=
    le_congr ((congrMul ((add_succ m zero).eqTrans (congrSucc (add_zero m))).eqSymm (.eqRefl v₀)).eqTrans
      (by ipra_ring))
      (.eqRefl _) (mul_le_mul_right v₀ hm)
  have hlt : Γ ⊢[PRAAx] lt (m * v₀) (two * k * v₀) :=
    le_trans (le_congr ((add_succ (m * v₀) zero).eqTrans (congrSucc (add_zero _)))
      (.eqRefl _) (add_le_add_left (m * v₀) hv)) h1
  exact lt_irrefl _ _ (lt_of_lt_of_le (lt_of_le_of_lt hd hlt) htarget)

/-- Multihomogeneous subvector count upper bound (`main.tex` Lemma `\ref{a:wcircuit}`):
if `η_c ≤ r` for all `c < B_0`, then `D = ∏_{c < B_0} (η_c + 1) ≤ (r + 1)^{B_0}`. -/
theorem multicolor_subvector_count_upper (etaBody : PTm 2) (B₀ x r : PTm n)
    (h : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift B₀) ⟶
      le (inst2 etaBody (var 0) (Syn.shift x)) (Syn.shift r))) :
    Γ ⊢[PRAAx] le (ap2 (prodF (succ etaBody)) B₀ x) (pw (succ r) B₀) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x)) (pw (succ (Syn.shift r)) (var 0))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst B₀) := by
    refine qfIndUpTo B₀ trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      exact le_congr (prod_zero _ _).eqSymm (pw_zero _).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift B₀) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift B₀) := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          le (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x)) (pw (succ (Syn.shift r)) (var 0)) :=
        Prf.hyp1
      have hci : Δ ⊢[PRAAx] le (inst2 etaBody (var 0) (Syn.shift x)) (Syn.shift r) :=
        ((allE_shift h).wk.wk).impE hlt
      have hcs : Δ ⊢[PRAAx] le (succ (inst2 etaBody (var 0) (Syn.shift x))) (succ (Syn.shift r)) :=
        le_congr ((add_succ _ zero).eqTrans (congrSucc (add_zero _)))
          ((add_succ _ zero).eqTrans (congrSucc (add_zero _))) (add_le_add_right one hci)
      have hp : Δ ⊢[PRAAx] ap2 (prodF (succ etaBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x) *
            succ (inst2 etaBody (var 0) (Syn.shift x)) :=
        prod_succ (Γ := Δ) (succ etaBody) (var 0) (Syn.shift x)
      exact le_congr hp.eqSymm (pw_succ (succ (Syn.shift r)) (var 0)).eqSymm
        (Common.mul_le_mul ih hcs)
  simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using main

/-- Multihomogeneous subvector count lower bound (`main.tex` Lemma `\ref{a:wcircuit}`):
`1 + ∑_{c < B_0} η_c ≤ ∏_{c < B_0} (η_c + 1)`. -/
theorem multicolor_subvector_count_lower (etaBody : PTm 2) (B₀ x : PTm n) :
    Γ ⊢[PRAAx] le (succ (ap2 (sumF etaBody) B₀ x)) (ap2 (prodF (succ etaBody)) B₀ x) := by
  let P : Fm PTm (n + 1) :=
    le (succ (ap2 (sumF etaBody) (var 0) (Syn.shift x))) (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst B₀) := by
    refine qfIndUpTo B₀ trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
        Syn.subst_inst_shift]
      exact le_congr (congrSucc (sum_zero _ _)).eqSymm (prod_zero _ _).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift B₀) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx]
          le (succ (ap2 (sumF etaBody) (var 0) (Syn.shift x)))
            (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x)) := Prf.hyp1
      have h1 : Δ ⊢[PRAAx] le one (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x)) :=
        le_trans (le_congr (.eqRefl one) ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
          (le_add_right one _)) ih
      have hs : Δ ⊢[PRAAx] ap2 (sumF etaBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF etaBody) (var 0) (Syn.shift x) + inst2 etaBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) etaBody (var 0) (Syn.shift x)
      have hp : Δ ⊢[PRAAx] ap2 (prodF (succ etaBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x) +
            ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x) *
              inst2 etaBody (var 0) (Syn.shift x) := by
        have h := prod_succ (Γ := Δ) (succ etaBody) (var 0) (Syn.shift x)
        change Δ ⊢[PRAAx] ap2 (prodF (succ etaBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x) *
            succ (inst2 etaBody (var 0) (Syn.shift x)) at h
        exact h.eqTrans
          ((congrMul (.eqRefl _) ((add_succ _ zero).eqTrans (congrSucc (add_zero _))).eqSymm).eqTrans
            (by ipra_ring))
      have hterm : Δ ⊢[PRAAx] le (inst2 etaBody (var 0) (Syn.shift x))
          (ap2 (prodF (succ etaBody)) (var 0) (Syn.shift x) * inst2 etaBody (var 0) (Syn.shift x)) :=
        le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h1)
      exact le_congr
        ((congrSucc hs).eqTrans (succ_add _ _).eqSymm).eqSymm
        hp.eqSymm
        (Common.add_le_add ih hterm)
  simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] using main

private theorem fact_one_le_local (a : PTm n) : Γ ⊢[PRAAx] le one (ap2 factF a zero) := by
  let P : Fm PTm (n + 1) := le one (ap2 factF (var 0) zero)
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst a) := by
    refine qfIndUpTo a trivial ?_ ?_
    · simp only [P, le, one, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero]
      exact le_congr (.eqRefl one) (fact_zero zero).eqSymm (le_refl one)
    · simp only [P, le, one, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero]
      refine .impI ?_
      have hsucc_pos : (lt (var 0) (Syn.shift a) :: P :: Γ.map Fm.shift) ⊢[PRAAx]
          le one (succ (var 0)) :=
        le_congr (.eqRefl one) ((succ_add zero _).eqTrans (congrSucc (zero_add _)))
          (le_add_right one (var 0))
      exact le_congr (.eqRefl one) (fact_succ (var 0) zero).eqSymm
        (Common.one_le_mul _ _ Prf.hyp1 hsucc_pos)
  simpa only [P, le, one, Fm.subst_eq, PTm.subst_monus, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero] using main

private theorem pw_le_pw_base_local {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) (e : PTm n) :
    Γ ⊢[PRAAx] le (pw a e) (pw b e) := by
  let Q : Fm PTm (n + 1) := le (pw (Syn.shift a) (var 0)) (pw (Syn.shift b) (var 0))
  have main : Γ ⊢[PRAAx] Q.subst (Syn.inst e) := by
    refine qfIndUpTo e trivial ?_ ?_
    · simp only [Q, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (pw_zero a).eqSymm (pw_zero b).eqSymm (le_refl one)
    · simp only [Q, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      have hsh : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := by
        have hs := Prf.shift h
        simpa only [le, Fm.shift, Syn.shift, Fm.subst_eq, PTm.subst_monus,
          ConciseIPRA.PTm.subst_zero] using hs
      exact le_congr (pw_succ _ _).eqSymm (pw_succ _ _).eqSymm
        (Common.mul_le_mul Prf.hyp1 hsh.wk.wk)
  simpa only [Q, le, Fm.subst_eq, PTm.subst_monus, subst_pw_local,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

/-- Multicolor binomial edge-weight bound (`main.tex` Lemma `\ref{a:wcircuit}`):
if `ρ_c ≤ η_c ≤ r` for all `c < B_0`, then `∏_{c < B_0} binom η_c ρ_c ≤ r^{∑_{c < B_0} ρ_c}`. -/
theorem multicolor_binom_prod_le_pow (etaBody rhoBody : PTm 2) (B₀ x r : PTm n)
    (hre : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift B₀) ⟶
      le (inst2 rhoBody (var 0) (Syn.shift x)) (inst2 etaBody (var 0) (Syn.shift x))))
    (her : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift B₀) ⟶
      le (inst2 etaBody (var 0) (Syn.shift x)) (Syn.shift r))) :
    Γ ⊢[PRAAx] le (ap2 (prodF (binom etaBody rhoBody)) B₀ x)
      (pw r (ap2 (sumF rhoBody) B₀ x)) := by
  let P : Fm PTm (n + 1) :=
    le (ap2 (prodF (binom etaBody rhoBody)) (var 0) (Syn.shift x))
      (pw (Syn.shift r) (ap2 (sumF rhoBody) (var 0) (Syn.shift x)))
  have main : Γ ⊢[PRAAx] P.subst (Syn.inst B₀) := by
    refine qfIndUpTo B₀ trivial ?_ ?_
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
      exact le_congr (prod_zero _ _).eqSymm
        ((congrPw (.eqRefl r) (sum_zero _ _)).eqTrans (pw_zero r)).eqSymm (le_refl one)
    · simp only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift B₀) :: P :: Γ.map Fm.shift
      have hlt : Δ ⊢[PRAAx] lt (var 0) (Syn.shift B₀) := Prf.hyp0
      have ih : Δ ⊢[PRAAx]
          le (ap2 (prodF (binom etaBody rhoBody)) (var 0) (Syn.shift x))
            (pw (Syn.shift r) (ap2 (sumF rhoBody) (var 0) (Syn.shift x))) := Prf.hyp1
      have hre_i := ((allE_shift hre).wk.wk).impE hlt
      have her_i := ((allE_shift her).wk.wk).impE hlt
      have hbin_le : Δ ⊢[PRAAx]
          le (binom (inst2 etaBody (var 0) (Syn.shift x)) (inst2 rhoBody (var 0) (Syn.shift x)))
            (pw (Syn.shift r) (inst2 rhoBody (var 0) (Syn.shift x))) :=
        le_trans
          (le_trans (le_congr (one_mul _) (.eqRefl _)
              (mul_le_mul_right _ (fact_one_le_local _)))
            (Algebra.DividedPowers.DworkSplittingValuation.fact_mul_binom_le_pow hre_i))
          (pw_le_pw_base_local her_i _)
      have hp : Δ ⊢[PRAAx] ap2 (prodF (binom etaBody rhoBody)) (succ (var 0)) (Syn.shift x) ≐
          ap2 (prodF (binom etaBody rhoBody)) (var 0) (Syn.shift x) *
            binom (inst2 etaBody (var 0) (Syn.shift x)) (inst2 rhoBody (var 0) (Syn.shift x)) := by
        have h := prod_succ (Γ := Δ) (binom etaBody rhoBody) (var 0) (Syn.shift x)
        have hsub : Syn.subst ![var 0, Syn.shift x] (binom etaBody rhoBody) =
            binom (inst2 etaBody (var 0) (Syn.shift x)) (inst2 rhoBody (var 0) (Syn.shift x)) := by
          simp only [binom, Combinatorics.Binomial.bden, subst_ap2, PTm.subst_mul,
            PTm.subst_monus, ConciseIPRA.PTm.subst_zero]; rfl
        rw [hsub] at h; exact h
      have hs : Δ ⊢[PRAAx] ap2 (sumF rhoBody) (succ (var 0)) (Syn.shift x) ≐
          ap2 (sumF rhoBody) (var 0) (Syn.shift x) + inst2 rhoBody (var 0) (Syn.shift x) :=
        sum_succ (Γ := Δ) rhoBody (var 0) (Syn.shift x)
      exact le_congr hp.eqSymm
        ((congrPw (.eqRefl _) hs).eqTrans (pw_add _ _ _)).eqSymm
        (Common.mul_le_mul ih hbin_le)
  simpa only [P, le, Fm.subst_eq, PTm.subst_monus, subst_ap2, subst_pw_local,
    ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using main

end LeanProofs.IPRA.Combinatorics.HermiteBitSharpeningAndWindowCircuits
