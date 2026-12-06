import IPRADerivations.Combinatorics.BellPascalInversion
import IPRADerivations.Combinatorics.BinomialTwo
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Combinatorics.BellStirling
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiLower
import IPRADerivations.Analysis.RationalArithmetic.Powers.PowerSums
import IPRADerivations.Core.BinderTactics

/-!
# Spivey's identity

Packet: `combinatorics/bell_numbers_ipra` (`thm:spivey`, `eq:spivey`, and the lower bound of
`eq:bell-product-bounds`): for all `n, m`,

  `B_{n+m} = ∑_{k ≤ n} ∑_{j ≤ m} C(n, k) S(m, j) j^{n−k} B_k`,

and hence `B_m B_n ≤ B_{m+n}`. The packet's proof is a bijection. Here, with
`G(n, j) = ∑_{k ≤ n} C(n, k) j^{n−k} B_k` (the umbral `𝓛((X + j)^n)`):

* `revision`: `C(n, k) C(k, i) = C(n, i) C(n − i, k − i)` for `i ≤ k ≤ n`;
* `conv_inner`: `∑_{k ≤ n} C(n, k) C(k, i) x^{n−k} = C(n, i) (x + 1)^{n−i}`, by the revision and the
  binomial theorem;
* `G_shift`: `∑_{k ≤ n} C(n, k) j^{n−k} B_{k+1} = G(n, j + 1)`, by the Bell recurrence, an exchange of
  sums and `conv_inner`;
* `G_succ`: `G(n + 1, j) = j G(n, j) + G(n, j + 1)`, by Pascal's rule (the derivative rule for
  `e^{jt} B(t)`);
* `F_succ`: with `F(n, m) = ∑_{j ≤ m} S(m, j) G(n, j)`, the Stirling recurrence gives
  `F(n, m + 1) = F(n + 1, m)`;
* `spivey`: `F(n, m) = B_{n+m}`, by induction on `m` for all `n` at once (a violation count over
  `n < M − m`), from `F(n, 0) = G(n, 0) = B_n`;
* `bell_product`: `B_m B_n ≤ B_{m+n}`, keeping the terms `k = n`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Combinatorics.BellSpivey

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (pw_one_base)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden pos_mul)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq mul_cancel)
open LeanProofs.IPRA.Combinatorics.Stirling (gle gle_of_le gle_above)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb congrGb gb_zero gb_self gb_above gb_pascal zB zsum inst2_z)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Combinatorics.BinomialTwo (bt S binomial_two bt_at fM fX fY)
open LeanProofs.IPRA.Combinatorics.StirlingBinomial (shift_y)
open LeanProofs.IPRA.Combinatorics.CatalanNarayana (le_of_lt_succ)
open LeanProofs.IPRA.Combinatorics.Bell (bell bell_succ recB inst2_rec bell_zero)
open LeanProofs.IPRA.Combinatorics.BellPascalInversion (congrBell lt_shift zero_window_step zero_window_entry)
open LeanProofs.IPRA.Combinatorics.Stirling (stir stir_zero stir_above stir_succ_zero)
open LeanProofs.IPRA.Combinatorics.StirlingPowers (congrStir)
open LeanProofs.IPRA.Combinatorics.StirlingBinomial (stir_rec)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eq_of_viol viol_of_eq)
open LeanProofs.IPRA.Analysis.PowerSums (sum_le)
open LeanProofs.IPRA.Probability.Independence (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem shift_succ (a : PTm n) : Syn.shift (succ a) = succ (Syn.shift a) := by simp [Syn.shift]

/-! ## The revision of binomial coefficients -/

/-- `C(n, k) C(k, i) = C(n, i) C(n − i, k − i)` for `i ≤ k ≤ n`. -/
theorem revision {N k i : PTm n} (hik : Γ ⊢[PRAAx] le i k) (hkn : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] gb N k * gb k i ≐ gb N i * gb (monus N i) (monus k i) := by
  have hin := le_trans hik hkn
  have a₁ := natEq (eq_add_of_le hik); have a₂ := natEq (eq_add_of_le hkn)
  -- `N − i = (k − i) + (N − k)`.
  have hNi : Γ ⊢[PRAAx] monus N i ≐ monus k i + monus N k := by
    have e : Γ ⊢[PRAAx] N ≐ (monus k i + monus N k) + i := by
      ipra_lc a₂ + a₁
    exact (congrMonus e (.eqRefl _)).eqTrans (add_monus _ _)
  have hle : Γ ⊢[PRAAx] le (monus k i) (monus N i) := le_of_eq_add hNi
  have e5 : Γ ⊢[PRAAx] monus (monus N i) (monus k i) ≐ monus N k :=
    (congrMonus hNi (.eqRefl _)).eqTrans (add_monus' _ _)
  have g₁ := natEq (gle_of_le hkn); have g₂ := natEq (gle_of_le hik); have g₃ := natEq (gle_of_le hin)
  have D := pos_mul (pos_mul (fact_pos (Γ := Γ) i) (fact_pos (Γ := Γ) (monus k i))) (fact_pos (Γ := Γ) (monus N k))
  have f₁ := natEq (binom_eq hkn); have f₂ := natEq (binom_eq hik); have f₃ := natEq (binom_eq hin)
  refine mul_cancel D ?_
  ipra_lc 𝔞 (fact i) * 𝔞 (fact (monus k i)) * 𝔞 (fact (monus N k)) * (𝔞 (binom N k) * 𝔞 (binom k i) * (𝔞 (gle i k) * g₁ + g₂) - 𝔞 (binom N i) * 𝔞 (binom (monus N i) (monus k i)) * (𝔞 (gle (monus k i) (monus N i)) * g₃ + natEq (gle_of_le hle))) -
    f₁ - 𝔞 (fact (monus N k)) * 𝔞 (binom N k) * f₂ + f₃ + 𝔞 (fact i) * 𝔞 (binom N i) * natEq (binom_eq hle) +
    𝔞 (fact i) * 𝔞 (binom N i) * 𝔞 (fact (monus k i)) * 𝔞 (binom (monus N i) (monus k i)) * natEq (congrAp2 factF e5 (.eqRefl zero) : Γ ⊢[PRAAx] fact (monus (monus N i) (monus k i)) ≐ fact (monus N k))

/-! ## The inner convolution -/

/-- `C(N, k) C(k, i) x^{N−k}`, over `0 = k`, `1 = ⟨N, ⟨i, x⟩⟩`. -/
abbrev cvB : PTm 2 := gb (fstT (var 1)) (var 0) * gb (var 0) (fstT (sndT (var 1))) *
  pw (sndT (sndT (var 1))) (monus (fstT (var 1)) (var 0))

abbrev CV {n : ℕ} (N i x : PTm n) : PTm n := ap2 (sumF cvB) (succ N) (pairT N (pairT i x))

theorem cv_at (k N i x : PTm n) :
    Γ ⊢[PRAAx] inst2 cvB k (pairT N (pairT i x)) ≐ gb N k * gb k i * pw x (monus N k) := by
  have h : inst2 cvB k (pairT N (pairT i x)) = gb (fstT (pairT N (pairT i x))) k *
      gb k (fstT (sndT (pairT N (pairT i x)))) *
      pw (sndT (sndT (pairT N (pairT i x)))) (monus (fstT (pairT N (pairT i x))) k) := by simp [inst2]
  rw [h]
  exact congrMul (congrMul (congrGb (fM _ _ _) (.eqRefl _)) (congrGb (.eqRefl _) (fX _ _ _)))
    (congrPw (fY _ _ _) (congrMonus (fM _ _ _) (.eqRefl _)))

/-- A term `k = i + l` of the inner sum, for `i + l ≤ N`. -/
theorem conv_pt {l i N x : PTm n} (hl : Γ ⊢[PRAAx] le l (monus N i)) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] inst2 (offB cvB) l (pairT i (pairT N (pairT i x))) ≐
      gb N i * inst2 bt l (pairT (monus N i) (pairT one x)) := by
  rw [inst2_offB]
  have a₁ := natEq (eq_add_of_le hi); have a₂ := natEq (eq_add_of_le hl)
  have eN : Γ ⊢[PRAAx] N ≐ monus (monus N i) l + (i + l) := by
    ipra_lc a₁ + a₂
  have hle : Γ ⊢[PRAAx] le (i + l) N := le_of_eq_add (eN.eqTrans (add_comm _ _))
  have em : Γ ⊢[PRAAx] monus N (i + l) ≐ monus (monus N i) l := (congrMonus eN (.eqRefl _)).eqTrans (add_monus _ _)
  have el : Γ ⊢[PRAAx] monus (i + l) i ≐ l := add_monus' _ _
  refine (congrInst2 cvB (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)).eqTrans ?_
  refine (cv_at _ _ _ _).eqTrans ?_
  refine (congrMul (revision (le_add_right i l) hle) (congrPw (.eqRefl _) em)).eqTrans ?_
  refine (congrMul (congrMul (.eqRefl _) (congrGb (.eqRefl _) el)) (.eqRefl _)).eqTrans ?_
  refine (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) ?_)
  refine .eqTrans ?_ (bt_at _ _ _ _).eqSymm
  have h : Γ ⊢[PRAAx] gb (monus N i) l * pw one l ≐ gb (monus N i) l :=
    (congrMul (.eqRefl _) (pw_one_base l)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  exact congrMul h.eqSymm (.eqRefl _)

/-- `∑_{k ≤ N} C(N, k) C(k, i) x^{N−k} = C(N, i) (x + 1)^{N−i}`. -/
theorem conv_inner (N i x : PTm n) : Γ ⊢[PRAAx] CV N i x ≐ gb N i * pw (succ x) (monus N i) := by
  refine .orE (lt_or_le N i) ?_ ?_
  · ipra_branch hl
    refine (sum_congr_bounded cvB zB (pairT N (pairT i x)) (pairT N (pairT i x)) (succ N) ?_).eqTrans
      ((zsum _ _).eqTrans (mul_eq_zero_of_left (gb_above hl)).eqSymm)
    ipra_enter [hk] with [hl]
    rw [inst2_z]
    have gz := gb_above (le_trans ((succ_monus_succ _ _).eqTrans (le_of_lt_succ hk)) hl)
    exact (cv_at _ _ _ _).eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_right gz))
  · ipra_branch hi
    have eS : (le i N :: Γ) ⊢[PRAAx] succ N ≐ i + succ (monus N i) := by ipra_lc natEq (eq_add_of_le hi)
    refine (congrAp2 (sumF cvB) eS (.eqRefl _)).eqTrans ((sum_split cvB i _ _).eqTrans ?_)
    have z₁ : (le i N :: Γ) ⊢[PRAAx] ap2 (sumF cvB) i (pairT N (pairT i x)) ≐ zero := by
      refine (sum_congr_bounded cvB zB (pairT N (pairT i x)) (pairT N (pairT i x)) i ?_).eqTrans (zsum _ _)
      ipra_enter [hk]
      rw [inst2_z]
      exact (cv_at _ _ _ _).eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_right (gb_above hk)))
    have hs : (le i N :: Γ) ⊢[PRAAx] ap2 (sumF (offB cvB)) (succ (monus N i)) (pairT i (pairT N (pairT i x))) ≐
        gb N i * S (monus N i) one x := by
      refine sum_scale _ _ _ _ _ _ ?_
      ipra_enter [hl] with [hi]
      exact conv_pt (le_of_lt_succ hl) hi
    refine (congrAdd z₁ hs).eqTrans ((zero_add _).eqTrans (congrMul (.eqRefl _) ?_))
    exact (binomial_two _ _ _).eqTrans (congrPw (by ipra_ring) (.eqRefl _))

/-! ## `G(n, j) = ∑_{k ≤ n} C(n, k) j^{n−k} B_k` -/

/-- Over `0 = k`, `1 = ⟨N, j⟩`. -/
abbrev gB : PTm 2 := gb (fstT (var 1)) (var 0) * pw (sndT (var 1)) (monus (fstT (var 1)) (var 0)) * bell (var 0)
/-- `C(N, k) j^{N−k} B_{k+1}`. -/
abbrev tB : PTm 2 := gb (fstT (var 1)) (var 0) * pw (sndT (var 1)) (monus (fstT (var 1)) (var 0)) * bell (succ (var 0))

abbrev G {n : ℕ} (N j : PTm n) : PTm n := ap2 (sumF gB) (succ N) (pairT N j)
abbrev T {n : ℕ} (N j : PTm n) : PTm n := ap2 (sumF tB) (succ N) (pairT N j)

theorem g_at (k N j : PTm n) : Γ ⊢[PRAAx] inst2 gB k (pairT N j) ≐ gb N k * pw j (monus N k) * bell k := by
  have h : inst2 gB k (pairT N j) = gb (fstT (pairT N j)) k * pw (sndT (pairT N j)) (monus (fstT (pairT N j)) k) *
      bell k := by simp [inst2]
  rw [h]
  exact congrMul (congrMul (congrGb (fst_pair _ _) (.eqRefl _)) (congrPw (snd_pair _ _) (congrMonus (fst_pair _ _) (.eqRefl _))))
    (.eqRefl _)

theorem t_at (k N j : PTm n) : Γ ⊢[PRAAx] inst2 tB k (pairT N j) ≐ gb N k * pw j (monus N k) * bell (succ k) := by
  have h : inst2 tB k (pairT N j) = gb (fstT (pairT N j)) k * pw (sndT (pairT N j)) (monus (fstT (pairT N j)) k) *
      bell (succ k) := by simp [inst2]
  rw [h]
  exact congrMul (congrMul (congrGb (fst_pair _ _) (.eqRefl _)) (congrPw (snd_pair _ _) (congrMonus (fst_pair _ _) (.eqRefl _))))
    (.eqRefl _)

/-- `C(k, i) B_i`, over `0 = i`, `1 = k`. -/
abbrev biB : PTm 2 := gb (var 1) (var 0) * bell (var 0)

theorem inst2_bi (i k : PTm n) : inst2 biB i k = gb k i * bell i := by simp [inst2]

/-- `∑_{i ≤ k} C(k, i) B_i = B_{k+1}`. -/
theorem bi_bell (k : PTm n) : Γ ⊢[PRAAx] ap2 (sumF biB) (succ k) k ≐ bell (succ k) := by
  refine .eqTrans ?_ (bell_succ k).eqSymm
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk]
  rw [inst2_bi, inst2_rec]
  exact congrMul ((congrMul (gle_of_le (le_of_lt_succ hk)) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)

/-- The sum may run past `i = k`. -/
theorem bi_ext {k N : PTm n} (h : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] ap2 (sumF biB) (succ N) k ≐ ap2 (sumF biB) (succ k) k := by
  have eD : Γ ⊢[PRAAx] succ N ≐ succ k + monus N k := by
    ipra_lc natEq (eq_add_of_le h)
  refine (congrAp2 (sumF biB) eD (.eqRefl _)).eqTrans ((sum_split biB (succ k) (monus N k) k).eqTrans ?_)
  refine (congrAdd (.eqRefl _) ?_).eqTrans (add_zero _)
  refine (sum_congr_bounded (offB biB) zB (pairT (succ k) k) (pairT (succ k) k) _ ?_).eqTrans (zsum _ _)
  ipra_enter [hi]
  rw [inst2_z, inst2_offB, inst2_bi]
  refine (congrMul (congrGb (snd_pair _ _) (congrAdd (fst_pair _ _) (.eqRefl _))) (.eqRefl _)).eqTrans ?_
  exact mul_eq_zero_of_left (gb_above (le_add_right _ _))

/-- `a(k, i, ⟨N, j⟩) = C(N, k) j^{N−k} · C(k, i) B_i`. -/
abbrev a3 : PTm 3 := gb (fstT (var 2)) (var 0) * pw (sndT (var 2)) (monus (fstT (var 2)) (var 0)) *
  (gb (var 0) (var 1) * bell (var 1))

theorem inst3_a (k i x : PTm n) : inst3 a3 k i x =
    gb (fstT x) k * pw (sndT x) (monus (fstT x) k) * (gb k i * bell i) := by simp [inst3]

/-- The row `k`: `∑_{i ≤ N} C(N, k) j^{N−k} C(k, i) B_i = C(N, k) j^{N−k} B_{k+1}`. -/
theorem row_pt {k N j : PTm n} (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] inst2 (oB a3) k (pairT (succ N) (pairT N j)) ≐ inst2 tB k (pairT N j) := by
  rw [inst2_oB]
  refine (congrAp2 (sumF (rowB a3)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans ?_
  have sc : Γ ⊢[PRAAx] ap2 (sumF (rowB a3)) (succ N) (pairT k (pairT N j)) ≐
      (gb N k * pw j (monus N k)) * ap2 (sumF biB) (succ N) k := by
    refine sum_scale _ _ _ _ _ _ ?_
    ipra_enter [hi]
    rw [inst2_rowB, inst3_a, inst2_bi]
    let k' := subst (fun i => var i.succ) k
    let N' := subst (fun i => var i.succ) N
    let j' := subst (fun i => var i.succ) j
    let s := snd_pair (Γ := lt (var 0) (succ N') :: Γ.map Fm.shift) k' (pairT N' j')
    exact congrMul (congrMul (congrGb s.fstE (fst_pair _ _)) (congrPw s.sndE (congrMonus s.fstE (fst_pair _ _))))
      (congrMul (congrGb (fst_pair _ _) (.eqRefl _)) (.eqRefl _))
  exact sc.eqTrans ((congrMul (.eqRefl _) ((bi_ext hk).eqTrans (bi_bell k))).eqTrans (t_at _ _ _).eqSymm)

/-- The column `i`: `∑_{k ≤ N} C(N, k) j^{N−k} C(k, i) B_i = C(N, i) (j + 1)^{N−i} B_i`. -/
theorem col_pt (i N j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB a3) i (pairT (succ N) (pairT N j)) ≐ inst2 gB i (pairT N (succ j)) := by
  rw [inst2_pB]
  refine (congrAp2 (sumF (colB a3)) (fst_pair _ _) (congrPairT (.eqRefl _) (snd_pair _ _))).eqTrans ?_
  have sc : Γ ⊢[PRAAx] ap2 (sumF (colB a3)) (succ N) (pairT i (pairT N j)) ≐ bell i * CV N i j := by
    refine sum_scale _ _ _ _ _ _ ?_
    ipra_enter [hk]
    rw [inst2_colB, inst3_a]
    let i' := subst (fun i => var i.succ) i
    let N' := subst (fun i => var i.succ) N
    let j' := subst (fun i => var i.succ) j
    let s := snd_pair (Γ := lt (var 0) (succ N') :: Γ.map Fm.shift) i' (pairT N' j')
    refine (congrMul (congrMul (congrGb s.fstE (.eqRefl _)) (congrPw s.sndE (congrMonus s.fstE (.eqRefl _))))
      (congrMul (congrGb (.eqRefl _) (fst_pair _ _)) (congrBell (fst_pair _ _)))).eqTrans ?_
    refine .eqTrans ?_ (congrMul (.eqRefl _) (cv_at _ _ _ _)).eqSymm
    ipra_ring
  refine sc.eqTrans ((congrMul (.eqRefl _) (conv_inner N i j)).eqTrans ?_)
  refine .eqTrans ?_ (g_at _ _ _).eqSymm
  ipra_ring

/-- `∑_{k ≤ n} C(n, k) j^{n−k} B_{k+1} = G(n, j + 1)`. -/
theorem G_shift (N j : PTm n) : Γ ⊢[PRAAx] T N j ≐ G N (succ j) := by
  have h₁ : Γ ⊢[PRAAx] T N j ≐ ap2 (sumF (oB a3)) (succ N) (pairT (succ N) (pairT N j)) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk]
    exact (row_pt (le_of_lt_succ hk)).eqSymm
  have h₂ : Γ ⊢[PRAAx] ap2 (sumF (pB a3)) (succ N) (pairT (succ N) (pairT N j)) ≐ G N (succ j) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk]
    exact col_pt _ _ _
  exact h₁.eqTrans ((fubini a3 _ _ _).eqTrans h₂)

/-! ## `G(n + 1, j) = j G(n, j) + G(n, j + 1)` -/

/-- `C(N, k + 1) j^{N−k} B_{k+1}`, over `0 = k`, `1 = ⟨N, j⟩`. -/
abbrev hB : PTm 2 := gb (fstT (var 1)) (succ (var 0)) * pw (sndT (var 1)) (monus (fstT (var 1)) (var 0)) *
  bell (succ (var 0))

theorem h_at (k N j : PTm n) :
    Γ ⊢[PRAAx] inst2 hB k (pairT N j) ≐ gb N (succ k) * pw j (monus N k) * bell (succ k) := by
  have h : inst2 hB k (pairT N j) = gb (fstT (pairT N j)) (succ k) * pw (sndT (pairT N j)) (monus (fstT (pairT N j)) k) *
      bell (succ k) := by simp [inst2]
  rw [h]
  exact congrMul (congrMul (congrGb (fst_pair _ _) (.eqRefl _)) (congrPw (snd_pair _ _) (congrMonus (fst_pair _ _) (.eqRefl _))))
    (.eqRefl _)

theorem gpas (k N j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody gB) k (pairT (succ N) j) ≐ inst2 (addBody hB tB) k (pairT N j) := by
  rw [inst2_shiftBody, inst2_addBody]
  refine (g_at _ _ _).eqTrans (.eqTrans ?_ (congrAdd (h_at _ _ _) (t_at _ _ _)).eqSymm)
  refine (congrMul (congrMul (gb_pascal _ _) (congrPw (.eqRefl _) (succ_monus_succ _ _))) (.eqRefl _)).eqTrans ?_
  ipra_ring

/-- `C(N, k + 1) j^{N−k} B_{k+1} = j · C(N, k + 1) j^{N−k−1} B_{k+1}`. -/
theorem hpt (k N j : PTm n) : Γ ⊢[PRAAx] inst2 hB k (pairT N j) ≐ j * inst2 (shiftBody gB) k (pairT N j) := by
  rw [inst2_shiftBody]
  refine (h_at _ _ _).eqTrans (.eqTrans ?_ (congrMul (.eqRefl _) (g_at _ _ _)).eqSymm)
  refine .orE (lt_or_le k N) ?_ ?_
  · ipra_branch hlt
    exact (congrMul (congrMul (.eqRefl _) ((congrPw (.eqRefl _) (Common.monus_succ_of_lt hlt)).eqTrans
      (pw_succ _ _))) (.eqRefl _)).eqTrans (by ipra_ring)
  · ipra_branch hle
    have z := gb_above (Common.succ_le_succ hle)
    exact (mul_eq_zero_of_left (mul_eq_zero_of_left z)).eqTrans
      (mul_eq_zero_of_right (mul_eq_zero_of_left (mul_eq_zero_of_left z))).eqSymm

theorem g_zero_term (N j : PTm n) : Γ ⊢[PRAAx] inst2 gB zero (pairT N j) ≐ pw j N :=
  (g_at _ _ _).eqTrans ((congrMul ((congrMul (gb_zero N) (congrPw (.eqRefl _) (monus_zero N))).eqTrans (one_mul _))
    bell_zero).eqTrans ((mul_comm _ _).eqTrans (one_mul _)))

/-- `G(N, j) = j^N + ∑_{k ≤ N} C(N, k + 1) j^{N−k−1} B_{k+1}`. -/
theorem G_split (N j : PTm n) :
    Γ ⊢[PRAAx] G N j ≐ pw j N + ap2 (sumF (shiftBody gB)) (succ N) (pairT N j) := by
  have ext : Γ ⊢[PRAAx] ap2 (sumF gB) (succ (succ N)) (pairT N j) ≐ G N j := by
    refine (sum_succ' gB (succ N) (pairT N j)).eqTrans ?_
    refine (congrAdd (.eqRefl _) ((g_at _ _ _).eqTrans ?_)).eqTrans (add_zero _)
    exact mul_eq_zero_of_left (mul_eq_zero_of_left (gb_above (le_refl (succ N))))
  exact ext.eqSymm.eqTrans ((sum_shift gB (succ N) (pairT N j)).eqTrans (congrAdd (g_zero_term N j) (.eqRefl _)))

/-- `G(n + 1, j) = j G(n, j) + G(n, j + 1)`. -/
theorem G_succ (N j : PTm n) : Γ ⊢[PRAAx] G (succ N) j ≐ j * G N j + G N (succ j) := by
  have s₁ := (sum_shift gB (succ N) (pairT (succ N) j) : Γ ⊢[PRAAx] _)
  have hs : Γ ⊢[PRAAx] ap2 (sumF (shiftBody gB)) (succ N) (pairT (succ N) j) ≐
      ap2 (sumF (addBody hB tB)) (succ N) (pairT N j) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hk]
    exact gpas _ _ _
  have hh : Γ ⊢[PRAAx] ap2 (sumF hB) (succ N) (pairT N j) ≐ j * ap2 (sumF (shiftBody gB)) (succ N) (pairT N j) := by
    refine sum_scale _ _ _ _ _ _ ?_
    ipra_enter [hk]
    exact hpt _ _ _
  ipra_lc natEq s₁ + natEq (g_zero_term (Γ := Γ) (succ N) j) + natEq (hs.eqTrans (sum_add _ _ _ _)) + natEq hh -
    𝔞 j * natEq (G_split (Γ := Γ) N j) + natEq (G_shift (Γ := Γ) N j) + natEq (pw_succ (Γ := Γ) j N)

theorem G_zero (N : PTm n) : Γ ⊢[PRAAx] G N zero ≐ bell N := by
  refine (sum_succ' gB N (pairT N zero)).eqTrans ?_
  have z : Γ ⊢[PRAAx] ap2 (sumF gB) N (pairT N zero) ≐ zero := by
    refine (sum_congr_bounded gB zB (pairT N zero) (pairT N zero) N ?_).eqTrans (zsum _ _)
    ipra_enter [hk]
    rw [inst2_z]
    exact (g_at _ _ _).eqTrans (mul_eq_zero_of_left (mul_eq_zero_of_right
      ((congrPw (.eqRefl _) (Common.monus_succ_of_lt hk)).eqTrans ((pw_succ _ _).eqTrans (mul_zero _)))))
  refine (congrAdd z ((g_at _ _ _).eqTrans ?_)).eqTrans (zero_add _)
  refine (congrMul ((congrMul (gb_self N) (congrPw (.eqRefl _) (monus_self N))).eqTrans ((congrMul (.eqRefl _)
    (pw_zero _)).eqTrans (one_mul _))) (.eqRefl _)).eqTrans (one_mul _)

/-! ## `F(n, m) = ∑_{j ≤ m} S(m, j) G(n, j)` -/

/-- `G(N, J)` read from `y = ⟨m, N⟩`. -/
abbrev GyT (J : PTm 2) : PTm 2 := ap2 (sumF gB) (succ (sndT (var 1))) (pairT (sndT (var 1)) J)

/-- Over `0 = j`, `1 = ⟨m, N⟩`. -/
abbrev fB : PTm 2 := stir (fstT (var 1)) (var 0) * GyT (var 0)
abbrev u1B : PTm 2 := succ (var 0) * stir (fstT (var 1)) (succ (var 0)) * GyT (succ (var 0))
abbrev u2B : PTm 2 := stir (fstT (var 1)) (var 0) * GyT (succ (var 0))
abbrev u3B : PTm 2 := stir (fstT (var 1)) (var 0) * (var 0 * GyT (var 0))

abbrev F {n : ℕ} (N m : PTm n) : PTm n := ap2 (sumF fB) (succ m) (pairT m N)

theorem gy (m N J : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF gB) (succ (sndT (pairT m N))) (pairT (sndT (pairT m N)) J) ≐ G N J :=
  congrAp2 (sumF gB) (congrSucc (snd_pair _ _)) (congrPairT (snd_pair _ _) (.eqRefl _))

theorem f_at (j m N : PTm n) : Γ ⊢[PRAAx] inst2 fB j (pairT m N) ≐ stir m j * G N j := by
  have h : inst2 fB j (pairT m N) = stir (fstT (pairT m N)) j *
      ap2 (sumF gB) (succ (sndT (pairT m N))) (pairT (sndT (pairT m N)) j) := by simp [inst2]
  rw [h]; exact congrMul (congrStir (fst_pair _ _) (.eqRefl _)) (gy _ _ _)

theorem u1_at (j m N : PTm n) :
    Γ ⊢[PRAAx] inst2 u1B j (pairT m N) ≐ succ j * stir m (succ j) * G N (succ j) := by
  have h : inst2 u1B j (pairT m N) = succ j * stir (fstT (pairT m N)) (succ j) *
      ap2 (sumF gB) (succ (sndT (pairT m N))) (pairT (sndT (pairT m N)) (succ j)) := by simp [inst2]
  rw [h]; exact congrMul (congrMul (.eqRefl _) (congrStir (fst_pair _ _) (.eqRefl _))) (gy _ _ _)

theorem u2_at (j m N : PTm n) : Γ ⊢[PRAAx] inst2 u2B j (pairT m N) ≐ stir m j * G N (succ j) := by
  have h : inst2 u2B j (pairT m N) = stir (fstT (pairT m N)) j *
      ap2 (sumF gB) (succ (sndT (pairT m N))) (pairT (sndT (pairT m N)) (succ j)) := by simp [inst2]
  rw [h]; exact congrMul (congrStir (fst_pair _ _) (.eqRefl _)) (gy _ _ _)

theorem u3_at (j m N : PTm n) : Γ ⊢[PRAAx] inst2 u3B j (pairT m N) ≐ stir m j * (j * G N j) := by
  have h : inst2 u3B j (pairT m N) = stir (fstT (pairT m N)) j *
      (j * ap2 (sumF gB) (succ (sndT (pairT m N))) (pairT (sndT (pairT m N)) j)) := by simp [inst2]
  rw [h]; exact congrMul (congrStir (fst_pair _ _) (.eqRefl _)) (congrMul (.eqRefl _) (gy _ _ _))

/-- The left side: `S(m + 1, j + 1) G(N, j + 1) = (j + 1) S(m, j + 1) G(N, j + 1) + S(m, j) G(N, j + 1)`. -/
theorem lpt (j m N : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftBody fB) j (pairT (succ m) N) ≐ inst2 (addBody u1B u2B) j (pairT m N) := by
  rw [inst2_shiftBody, inst2_addBody]
  refine (f_at _ _ _).eqTrans (.eqTrans ?_ (congrAdd (u1_at _ _ _) (u2_at _ _ _)).eqSymm)
  refine (congrMul (stir_rec _ _) (.eqRefl _)).eqTrans ?_
  ipra_ring

/-- The right side: `S(m, j) G(N + 1, j) = S(m, j) (j G(N, j)) + S(m, j) G(N, j + 1)`. -/
theorem rpt (j m N : PTm n) :
    Γ ⊢[PRAAx] inst2 fB j (pairT m (succ N)) ≐ inst2 (addBody u3B u2B) j (pairT m N) := by
  rw [inst2_addBody]
  refine (f_at _ _ _).eqTrans (.eqTrans ?_ (congrAdd (u3_at _ _ _) (u2_at _ _ _)).eqSymm)
  refine (congrMul (.eqRefl _) (G_succ _ _)).eqTrans ?_
  ipra_ring

/-- `∑_{j ≤ m} S(m, j) j G(N, j) = ∑_{j ≤ m} (j + 1) S(m, j + 1) G(N, j + 1)`. -/
theorem u31 (m N : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF u3B) (succ m) (pairT m N) ≐ ap2 (sumF u1B) (succ m) (pairT m N) := by
  have ext : Γ ⊢[PRAAx] ap2 (sumF u3B) (succ (succ m)) (pairT m N) ≐ ap2 (sumF u3B) (succ m) (pairT m N) := by
    refine (sum_succ' _ _ _).eqTrans ((congrAdd (.eqRefl _) ((u3_at _ _ _).eqTrans ?_)).eqTrans (add_zero _))
    exact mul_eq_zero_of_left (stir_above (le_refl _))
  have z : Γ ⊢[PRAAx] inst2 u3B zero (pairT m N) ≐ zero :=
    (u3_at _ _ _).eqTrans (mul_eq_zero_of_right (zero_mul _))
  have sh : Γ ⊢[PRAAx] ap2 (sumF (shiftBody u3B)) (succ m) (pairT m N) ≐ ap2 (sumF u1B) (succ m) (pairT m N) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj]
    rw [inst2_shiftBody]
    refine (u3_at _ _ _).eqTrans (.eqTrans ?_ (u1_at _ _ _).eqSymm)
    ipra_ring
  exact ext.eqSymm.eqTrans ((sum_shift _ _ _).eqTrans ((congrAdd z sh).eqTrans (zero_add _)))

/-- `F(N, m + 1) = F(N + 1, m)`. -/
theorem F_succ (N m : PTm n) : Γ ⊢[PRAAx] F N (succ m) ≐ F (succ N) m := by
  have s := sum_shift (Γ := Γ) fB (succ m) (pairT (succ m) N)
  have z : Γ ⊢[PRAAx] inst2 fB zero (pairT (succ m) N) ≐ zero :=
    (f_at _ _ _).eqTrans (mul_eq_zero_of_left (stir_succ_zero _))
  have hl : Γ ⊢[PRAAx] ap2 (sumF (shiftBody fB)) (succ m) (pairT (succ m) N) ≐
      ap2 (sumF (addBody u1B u2B)) (succ m) (pairT m N) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj]
    exact lpt _ _ _
  have hr : Γ ⊢[PRAAx] F (succ N) m ≐ ap2 (sumF (addBody u3B u2B)) (succ m) (pairT m N) := by
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj]
    exact rpt _ _ _
  refine s.eqTrans ((congrAdd z (hl.eqTrans (sum_add _ _ _ _))).eqTrans ?_)
  refine (zero_add _).eqTrans (.eqTrans ?_ (hr.eqTrans (sum_add _ _ _ _)).eqSymm)
  exact congrAdd (u31 m N).eqSymm (.eqRefl _)

theorem F_zero (N : PTm n) : Γ ⊢[PRAAx] F N zero ≐ bell (N + zero) := by
  refine ((sum_singleton _ _).eqTrans (f_at _ _ _)).eqTrans ?_
  exact (congrMul stir_zero (G_zero N)).eqTrans ((one_mul _).eqTrans (congrBell (add_zero N)).eqSymm)

/-! ## The induction -/

/-- `1 ∸ [F(N, m) = B_{N+m}]`, over `0 = N`, `1 = m`. -/
abbrev vB : PTm 2 := monus one (eqb (F (var 0) (var 1)) (bell (var 0 + var 1)))

theorem inst2_v (N m : PTm n) : inst2 vB N m = monus one (eqb (F N m) (bell (N + m))) := by simp [inst2]

theorem psi_base (M : PTm n) : Γ ⊢[PRAAx] ap2 (sumF vB) (monus M zero) zero ≐ zero := by
  refine sum_zero_of_all vB zero ?_ _
  ipra_enter []
  rw [inst2_v]
  exact viol_of_eq (F_zero (var 0))

theorem step_pt {M m j : PTm n} (ih : Γ ⊢[PRAAx] ap2 (sumF vB) (monus M m) m ≐ zero)
    (hj : Γ ⊢[PRAAx] lt j (monus M (succ m))) :
    Γ ⊢[PRAAx] monus one (eqb (F j (succ m)) (bell (j + succ m))) ≐ zero := by
  have v := sum_zero_elim vB ih (lt_shift hj)
  rw [inst2_v] at v
  exact viol_of_eq ((F_succ j m).eqTrans ((eq_of_viol v).eqTrans (congrBell (by ipra_ring))))

theorem psi_step {M m : PTm n} (ih : Γ ⊢[PRAAx] ap2 (sumF vB) (monus M m) m ≐ zero) :
    Γ ⊢[PRAAx] ap2 (sumF vB) (monus M (succ m)) (succ m) ≐ zero := by
  refine zero_window_step vB ih (.impI ?_)
  rw [inst2_v]
  exact step_pt Prf.hyp0 Prf.hyp1

/-- `eq:spivey`: `B_{n+m} = ∑_{j ≤ m} S(m, j) ∑_{k ≤ n} C(n, k) j^{n−k} B_k`. -/
theorem spivey (N m : PTm n) : Γ ⊢[PRAAx] F N m ≐ bell (N + m) := by
  have v := zero_window_entry (Γ := Γ) vB N m (psi_base _) (psi_step Prf.hyp0)
  rw [inst2_v] at v
  exact eq_of_viol v

/-! ## The product bound -/

/-- `S(m, j) B_N`, over `0 = j`, `1 = ⟨m, N⟩`. -/
abbrev lB : PTm 2 := stir (fstT (var 1)) (var 0) * bell (sndT (var 1))

theorem G_ge (N j : PTm n) : Γ ⊢[PRAAx] le (bell N) (G N j) := by
  have t := term_le_sum (Γ := Γ) gB (i := N) (x := pairT N j) ((succ_monus_succ _ _).eqTrans (le_refl N))
  refine le_congr ((g_at _ _ _).eqTrans ?_) (.eqRefl _) t
  exact (congrMul ((congrMul (gb_self N) (congrPw (.eqRefl _) (monus_self N))).eqTrans ((congrMul (.eqRefl _)
    (pw_zero _)).eqTrans (one_mul _))) (.eqRefl _)).eqTrans (one_mul _)

private theorem l_at (j m N : PTm n) : Γ ⊢[PRAAx] inst2 lB j (pairT m N) ≐ stir m j * bell N := by
  have h : inst2 lB j (pairT m N) = stir (fstT (pairT m N)) j * bell (sndT (pairT m N)) := by simp [inst2]
  rw [h]
  exact congrMul (congrStir (fst_pair _ _) (.eqRefl _)) (congrBell (snd_pair _ _))

/-- The lower bound of `eq:bell-product-bounds`: `B_m B_n ≤ B_{m+n}`. -/
theorem bell_product (m N : PTm n) : Γ ⊢[PRAAx] le (bell m * bell N) (bell (m + N)) := by
  have hle : Γ ⊢[PRAAx] le (ap2 (sumF lB) (succ m) (pairT m N)) (F N m) := by
    refine sum_le _ _ _ _ ?_
    ipra_enter [hj]
    exact le_congr (l_at _ _ _).eqSymm (f_at _ _ _).eqSymm
      (LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.le_mul_mono (le_refl _) (G_ge _ _))
  have hs : Γ ⊢[PRAAx] ap2 (sumF lB) (succ m) (pairT m N) ≐ bell N * ap2 (sumF LeanProofs.IPRA.Combinatorics.BellStirling.tB) (succ m) m := by
    refine sum_scale _ _ _ _ _ _ ?_
    ipra_enter [hj]
    rw [LeanProofs.IPRA.Combinatorics.BellStirling.inst2_t]
    exact (l_at _ _ _).eqTrans (mul_comm _ _)
  have hb := (hs.eqTrans ((congrMul (.eqRefl _) (LeanProofs.IPRA.Combinatorics.BellStirling.bell_stirling m)).eqTrans (mul_comm _ _)))
  exact le_congr hb ((spivey N m).eqTrans (congrBell (add_comm _ _))) hle

end LeanProofs.IPRA.Combinatorics.BellSpivey
