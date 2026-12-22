import IPRADerivations.Core.Powers
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.AntitoneBits

/-!
# Dyadic approximations to reciprocal rational powers

For positive `n` and `b`, the integer numerator `⌊2^k n^(−a/b)⌋` is
the largest `j ≤ 2^k` satisfying `j^b n^a ≤ 2^(kb)`. Counting the
successful tests gives a primitive recursive term at every precision.

    rootWeight k a b n = Σ_{j < 2^k} [(j + 1)^b · n^a ≤ 2^(kb)].

The body `rwB` reads the parameter `⟨b, ⟨A, T⟩⟩` packed by `rwPack`,
where `A = n^a` and `T = 2^(kb)`. The bit `rwLe x y = 1 ∸ (x ∸ y)`
tests whether `x ≤ y`. The cutoff theorem in `Foundations/AntitoneBits`
turns the sum of these bits into a bound on the last successful test.

For `w = rootWeight k a b n`, the main results are

* `rw_le` gives `w ≤ 2^k`.
* `rw_spec_le` gives `w^b n^a ≤ 2^(kb)` for positive `b`.
* `rw_spec_gt` gives `2^(kb) < (w + 1)^b n^a` whenever `w < 2^k`.
* `rw_unique` proves that these bounds determine `w`.
* `rw_anti` proves that `w` is nonincreasing in `n`.
* `rw_one` evaluates the weight at index one.
* `root_weight_at_one` reduces exponent one to integer division.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm (monus pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {d : Nat} {Γ : List (Fm PTm d)}

/-! ## The comparison bit -/

/-- The comparison bit `[x ≤ y] = 1 ∸ (x ∸ y)`. -/
abbrev rwLe (x y : PTm d) : PTm d := monus (succ zero) (monus x y)

theorem rwLe_of_le {x y : PTm d} (h : Γ ⊢[PRAAx] le x y) : Γ ⊢[PRAAx] rwLe x y ≐ one :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

theorem rwLe_of_lt {x y : PTm d} (h : Γ ⊢[PRAAx] lt y x) : Γ ⊢[PRAAx] rwLe x y ≐ zero :=
  Common.one_le_monus_of_lt y x h

theorem rwLe_cases (x y : PTm d) : Γ ⊢[PRAAx] (rwLe x y ≐ zero) ⋎ (rwLe x y ≐ one) :=
  .orE (lt_or_le y x) (.orI₁ (rwLe_of_lt Prf.hyp0)) (.orI₂ (rwLe_of_le Prf.hyp0))

theorem rwLe_le_of_one {x y : PTm d} (h : Γ ⊢[PRAAx] rwLe x y ≐ one) : Γ ⊢[PRAAx] le x y :=
  .orE (lt_or_le y x) (succ_ne_zero' _ (h.wk.eqSymm.eqTrans (rwLe_of_lt Prf.hyp0))) Prf.hyp0

theorem rwLe_lt_of_zero {x y : PTm d} (h : Γ ⊢[PRAAx] rwLe x y ≐ zero) : Γ ⊢[PRAAx] lt y x :=
  .orE (lt_or_le y x) Prf.hyp0 (succ_ne_zero' _ ((rwLe_of_le Prf.hyp0).eqSymm.eqTrans h.wk))

/-- The bit is antitone in its left argument. -/
theorem rwLe_anti {x x' y : PTm d} (h : Γ ⊢[PRAAx] le x x') :
    Γ ⊢[PRAAx] le (rwLe x' y) (rwLe x y) := by
  ipra_rcases lt_or_le y x' as hlt | hx' with [h]
  · ipra_rw [rwLe_of_lt hlt]
    exact zero_le _
  · ipra_rw [rwLe_of_le hx', rwLe_of_le (le_trans h hx')]
    exact le_refl _

/-! ## The weight -/

/-- `[(j + 1)^b · A ≤ T]`, with `j` in variable `0` and `⟨b, ⟨A, T⟩⟩` in variable `1`. -/
def rwB : PTm 2 :=
  rwLe (pw (succ (var 0)) (fstT (var 1)) * fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- The packed parameter `⟨b, ⟨A, T⟩⟩`. -/
abbrev rwPack (b A T : PTm d) : PTm d := pairT b (pairT A T)

/-- `⌊2^k n^(−a/b)⌋ = Σ_{j < 2^k} [(j + 1)^b n^a ≤ 2^(kb)]`. -/
def rootWeight (k a b n : PTm d) : PTm d :=
  ap2 (sumF rwB) (pw two k) (rwPack b (pw n a) (pw two (k * b)))

ipra_subst rootWeight [rwPack]

theorem rootWeight_eq_sum (k a b n : PTm d) :
    rootWeight k a b n = ap2 (sumF rwB) (pw two k) (rwPack b (pw n a) (pw two (k * b))) := rfl

theorem inst2_rwB (j y : PTm d) :
    inst2 rwB j y = rwLe (pw (succ j) (fstT y) * fstT (sndT y)) (sndT (sndT y)) := by
  simp only [inst2, rwB, rwLe, pw, PTm.subst_mul, PTm.subst_monus, subst_ap2, subst_fstT, subst_sndT,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

theorem shift_rwPack (b A T : PTm d) :
    Syn.shift (rwPack b A T) = rwPack (Syn.shift b) (Syn.shift A) (Syn.shift T) := by
  simp only [rwPack, Syn.shift, subst_pairT]

/-- The term `j` of the count, read off the packed parameter. -/
theorem rw_term (j b A T : PTm d) :
    Γ ⊢[PRAAx] inst2 rwB j (rwPack b A T) ≐ rwLe (pw (succ j) b * A) T := by
  rw [inst2_rwB]
  have hs := snd_pair (Γ := Γ) b (pairT A T)
  ipra_rw [fst_pair (Γ := Γ) b (pairT A T), hs.fstE, hs.sndE]

theorem rwB_bit {m : ℕ} {Δ : List (Fm PTm m)} (j y : PTm m) :
    Δ ⊢[PRAAx] (inst2 rwB j y ≐ zero) ⋎ (inst2 rwB j y ≐ one) := by
  rw [inst2_rwB]
  exact rwLe_cases _ _

theorem rwB_anti {m : ℕ} {Δ : List (Fm PTm m)} {i j : PTm m} (y : PTm m)
    (h : Δ ⊢[PRAAx] le i j) : Δ ⊢[PRAAx] le (inst2 rwB j y) (inst2 rwB i y) := by
  simp only [inst2_rwB]
  exact rwLe_anti (mul_le_mul_right (fstT (sndT y)) (pw_le_pw (fstT y) (Order.succ_le_succ h)))

/-- The body of the weight is an antitone 0/1 body. -/
theorem rwB_bits : AntitoneBits rwB :=
  ⟨fun j y => rwB_bit j y, fun y h => rwB_anti y h⟩

/-- `0^b = 0` for `b ≥ 1`. -/
theorem rw_pw_zero_base {b : PTm d} (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] pw (zero : PTm d) b ≐ zero :=
  (congrAp2 powF (Common.pos_of_one_le hb) (.eqRefl zero)).eqTrans
    ((pw_succ zero (pred b)).eqTrans (mul_zero _))

/-! ## The characterization -/

private theorem rw_succ_admissible (k a b n : PTm d) {j : PTm d}
    (hj : Γ ⊢[PRAAx] lt j (rootWeight k a b n)) :
    Γ ⊢[PRAAx] le (pw (succ j) b * pw n a) (pw two (k * b)) :=
  rwLe_le_of_one ((rw_term j b (pw n a) (pw two (k * b))).eqSymm.eqTrans
    (sum_threshold_below rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b))) hj))

/-- The weight is admissible: `w^b n^a ≤ 2^(kb)` (for `b ≥ 1`). -/
theorem rw_spec_le (k a b n : PTm d) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (pw (rootWeight k a b n) b * pw n a) (pw two (k * b)) := by
  ipra_rcases zero_or_succ (rootWeight k a b n) as hw0 | hw with [hb]
  · ipra_rw [hw0, rw_pw_zero_base hb, zero_mul]
    exact zero_le _
  · let Δ := (rootWeight k a b n ≐ succ (pred (rootWeight k a b n))) :: Γ
    have hlt : Δ ⊢[PRAAx] lt (pred (rootWeight k a b n)) (rootWeight k a b n) :=
      le_congr (.eqRefl _) hw.eqSymm (le_refl _)
    ipra_rw [hw]
    exact rw_succ_admissible k a b n hlt

/-- The weight is at most `2^k`. -/
theorem rw_le (k a b n : PTm d) : Γ ⊢[PRAAx] le (rootWeight k a b n) (pw two k) :=
  sum_threshold_le rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b)))

/-- The weight is maximal: below `2^k`, the next candidate is not admissible. -/
theorem rw_spec_gt (k a b n : PTm d) (h : Γ ⊢[PRAAx] lt (rootWeight k a b n) (pw two k)) :
    Γ ⊢[PRAAx] lt (pw two (k * b)) (pw (succ (rootWeight k a b n)) b * pw n a) := by
  have h0 : Γ ⊢[PRAAx] inst2 rwB (rootWeight k a b n) (rwPack b (pw n a) (pw two (k * b))) ≐ zero :=
    sum_threshold_at rwB rwB_bits (pw two k) (rwPack b (pw n a) (pw two (k * b))) h
  have h1 : Γ ⊢[PRAAx] rwLe (pw (succ (rootWeight k a b n)) b * pw n a) (pw two (k * b)) ≐ zero :=
    (rw_term (rootWeight k a b n) b (pw n a) (pw two (k * b))).eqSymm.eqTrans h0
  exact rwLe_lt_of_zero h1

/-- A larger term below the root has a smaller weight. -/
theorem rw_term_anti {j b A A' T : PTm d} (h : Γ ⊢[PRAAx] le A A') :
    Γ ⊢[PRAAx] le (inst2 rwB j (rwPack b A' T)) (inst2 rwB j (rwPack b A T)) :=
  le_congr (rw_term j b A' T).eqSymm (rw_term j b A T).eqSymm
    (rwLe_anti (mul_le_mul_left (pw (succ j) b) h))

/-- The weights decrease along `n`. -/
theorem rw_anti (k a b : PTm d) {n n' : PTm d} (h : Γ ⊢[PRAAx] le n n') :
    Γ ⊢[PRAAx] le (rootWeight k a b n') (rootWeight k a b n) := by
  apply sum_le_params
  ipra_enter [_hi] with [h] using [shift_rwPack]
  exact rw_term_anti (pw_le_pw (Syn.shift a) h)

/-- Uniqueness: an admissible `j ≤ 2^k` whose successor is not admissible (when `j < 2^k`) is the
weight. -/
theorem rw_unique (k a b n : PTm d) {j : PTm d} (hj : Γ ⊢[PRAAx] le j (pw two k))
    (h1 : Γ ⊢[PRAAx] le (pw j b * pw n a) (pw two (k * b)))
    (h2 : Γ ⊢[PRAAx] (lt j (pw two k) ⟶ lt (pw two (k * b)) (pw (succ j) b * pw n a))) :
    Γ ⊢[PRAAx] rootWeight k a b n ≐ j := by
  refine le_antisymm ?_ ?_
  · ipra_rcases lt_or_le j (rootWeight k a b n) as hlt | hle with [hj, h2]
    · exact le_lt_absurd _ (rw_succ_admissible k a b n hlt)
        (Prf.impE h2 (lt_of_lt_of_le hlt (rw_le k a b n)))
    · exact hle
  · ipra_rcases lt_or_le (rootWeight k a b n) j as hlt | hle with [hj, h1]
    · exact le_lt_absurd _ (le_trans (mul_le_mul_right (pw n a) (pw_le_pw b hlt)) h1)
        (rw_spec_gt k a b n (lt_of_lt_of_le hlt hj))
    · exact hle

/-- At `n = 1` every candidate is admissible: the weight is `2^k`. -/
theorem rw_one (k a b : PTm d) : Γ ⊢[PRAAx] rootWeight k a b one ≐ pw two k := by
  refine rw_unique k a b one (le_refl _) ?_ (.impI (lt_irrefl _ _ Prf.hyp0))
  ipra_rw [pw_base_one a, Common.mul_one_right, pw_pow two k b]
  exact le_refl _

/-- At exponent one the weight is the dyadic numerator divided by the positive index. -/
theorem root_weight_at_one {k : Nat} {Γ : List (Fm PTm k)} (K i : PTm k) :
    Γ ⊢[PRAAx] rootWeight K one one (succ i) ≐ quo (pw two K) (succ i) := by
  refine rw_unique K one one _ (Division.quo_le_self (.eqRefl (succ i))) ?_ (.impI ?_)
  · ipra_rw [pw_one, pw_one, Common.mul_one_right K]
    exact Division.quo_mul_le (.eqRefl _)
  · ipra_rw [Common.mul_one_right K, pw_one, pw_one, mul_comm _ (succ i)]
    exact Division.lt_mul_succ_quo (.eqRefl _)

/-! ## Weights as a summand -/

/-- The evaluator weight `⌊2^k n^(−a/b)⌋` as a body: variable `0 = n`, variable `1 = ⟨k, ⟨a, b⟩⟩`. -/
def rwG : PTm 2 := rootWeight (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

theorem inst2_rwG (n w : PTm d) :
    inst2 rwG n w = rootWeight (fstT w) (fstT (sndT w)) (sndT (sndT w)) n := by
  simp only [inst2, rwG, subst_rootWeight, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]

/-- `rootWeight` respects equations in all four arguments. -/
theorem etl_rw_congr {K K' a a' b b' n n' : PTm d} (hK : Γ ⊢[PRAAx] K ≐ K') (ha : Γ ⊢[PRAAx] a ≐ a')
    (hb : Γ ⊢[PRAAx] b ≐ b') (hn : Γ ⊢[PRAAx] n ≐ n') :
    Γ ⊢[PRAAx] rootWeight K a b n ≐ rootWeight K' a' b' n' :=
  congrAp2 (sumF rwB) (congrAp2 powF hK (.eqRefl two))
    (Common.congrPairT hb (Common.congrPairT (congrAp2 powF ha hn)
      (congrAp2 powF (congrMul hK hb) (.eqRefl two))))

/-- `rwG(n, ⟨k, ⟨a, b⟩⟩) = ⌊2^k n^(−a/b)⌋`. -/
theorem rwG_at (K a b n : PTm d) :
    Γ ⊢[PRAAx] inst2 rwG n (pairT K (pairT a b)) ≐ rootWeight K a b n := by
  rw [inst2_rwG]
  exact etl_rw_congr (fst_pair _ _) (Prf.fstE (snd_pair _ _)) (Prf.sndE (snd_pair _ _)) (.eqRefl _)

/-- `∀ n, rwG(n + 1, z) ≤ rwG(n, z)`. -/
theorem rwG_anti (z : PTm d) :
    Γ ⊢[PRAAx] Fm.all (le (inst2 rwG (succ (var 0)) (Syn.shift z)) (inst2 rwG (var 0) (Syn.shift z))) := by
  refine .allI ?_
  simp only [inst2_rwG]
  exact rw_anti _ _ _ (le_succ_self (var 0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
