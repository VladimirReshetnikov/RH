import IPRADerivations.Foundations.NaturalDistance
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.WeightedCharacterWindows
import IPRADerivations.Analysis.Exponential.RationalPowers.RootWeightPrecision
import IPRADerivations.Core.ScaledSumOrder

/-!
# Refining the precision of a weighted character window

Increasing precision by `r` sends each numerator `w` into the interval
`[2^r w, 2^r w + 2^r − 1]`. The rounding errors have one sign. In a
difference of rows with the same mass, the larger of the two errors
therefore bounds the discrepancy.

In `L` complete periods of length `q` with `B` entries of each sign,
the error costs at most `(2^r − 1) L B`. When `2B ≤ q` and the initial
denominator covers `L · (qL)`, the normalized cost is below `1/(2L)`
for positive `L`. At exponent one the tail costs at most another `1/(2L)`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Foundations.NaturalDistance (absd absd_pair_triangle)

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev dataAt (q t s K a b : PTm k) :=
  pairT (pairT s (pairT q t)) (pairT s (pairT K (pairT a b)))

/-- Sum the row `χ` on `[s, s+N)` with the dyadic weights for exponent `a/b`. -/
abbrev dyadicWindow (χ : PTm 2) (q t s N K a b : PTm k) : PTm k :=
  ap2 (sumF (tailB χ rwG)) N (pairT (pairT s (pairT q t)) (pairT s (pairT K (pairT a b))))

private theorem refinement_at (χ : PTm 2) (q t s i K r a b : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    let w (J : PTm k) := inst2 (tailB χ rwG) i (dataAt q t s J a b)
    let c := inst2 (offB (perB χ)) i (pairT s (pairT q t))
    Γ ⊢[PRAAx] le (pw two r * w K) (one * w (K + r)) ⋏
      le (one * w (K + r)) (pw two r * w K + pred (pw two r) * c) := by
  intro w c
  have read (J : PTm k) : Γ ⊢[PRAAx] w J ≐ c * rootWeight J a b (s + i) :=
    (tailB_at χ rwG i s q t (pairT J (pairT a b))).eqTrans
      (congrMul (offPer_at χ i s q t).eqSymm (rwG_at J a b (s + i)))
  have h := rw_precision_nested K r a b (s + i) hb
  have step := Common.pos_of_one_le (pw_one_le (Γ := Γ) Common.one_le_two r)
  have coarse := congrMul (.eqRefl (pw two r)) (read K).eqSymm
  have fine := congrMul (.eqRefl one) (read (K + r)).eqSymm
  exact .andI (le_congr coarse fine (by ipra_le 𝔞 c * sl h.andE₁))
    (le_congr fine (congrAdd coarse (.eqRefl (pred (pw two r) * c)))
      (by ipra_le 𝔞 c * sl h.andE₂ with 𝔞 c * natEq step))

/-- A one-sided error of at most `2^r − 1` per unit of row mass, at any offset. -/
theorem dyadic_window_precision (χ : PTm 2) (q t s N K r a b : PTm k) (hb : Γ ⊢[PRAAx] le one b) :
    let U := dyadicWindow χ q t s N K a b
    let V := dyadicWindow χ q t s N (K + r) a b
    Γ ⊢[PRAAx] le (pw two r * U) V ⋏ le V (pw two r * U + pred (pw two r) * perWindow χ s N q t) := by
  intro U V
  let f := tailB χ rwG
  let x := dataAt q t s K a b
  let y := dataAt q t s (K + r) a b
  refine .andI (le_congr (.eqRefl _) (one_mul _) (sum_scaled_le_scaled f f (pw two r) one N x y ?_))
    (le_congr (one_mul _) (.eqRefl _) (sum_scaled_le_weighted_pair f f (offB (perB χ)) one
      (pw two r) (pred (pw two r)) y x (pairT s (pairT q t)) N ?_))
  · ipra_enter [_hi] with [hb] using [x, y, dataAt, subst_pairT, subst_le, pw, two, one]
    exact (refinement_at χ (Syn.shift q) (Syn.shift t) (Syn.shift s) (var 0)
      (Syn.shift K) (Syn.shift r) (Syn.shift a) (Syn.shift b) hb).andE₁
  · ipra_enter [_hi] with [hb] using [x, y, dataAt, subst_pairT, subst_le, pw, two, one]
    exact (refinement_at χ (Syn.shift q) (Syn.shift t) (Syn.shift s) (var 0)
      (Syn.shift K) (Syn.shift r) (Syn.shift a) (Syn.shift b) hb).andE₂

/-- At a whole-period cutoff, charge rounding to one sign of a balanced row. -/
theorem dyadic_block_precision (P M : PTm 2) {q t N K L b : PTm k} (s r a : PTm k)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] le one b)
    (hm : Γ ⊢[PRAAx] ap2 (sumF P) q t ≐ ap2 (sumF M) q t)
    (hB : Γ ⊢[PRAAx] le (two * ap2 (sumF M) q t) q)
    (hN : Γ ⊢[PRAAx] N ≐ q * L) (hK : Γ ⊢[PRAAx] le (L * N) (pw two K)) :
    let U (χ : PTm 2) := dyadicWindow χ q t s N K a b
    let V (χ : PTm 2) := dyadicWindow χ q t s N (K + r) a b
    Γ ⊢[PRAAx] le (two * L * absd (V P + pw two r * U M) (V M + pw two r * U P))
      (pred (pw two r) * pw two K) := by
  intro U V
  let B := ap2 (sumF M) q t
  let S := pw two r
  have row (χ : PTm 2) (e : Γ ⊢[PRAAx] ap2 (sumF χ) q t ≐ B) :
      Γ ⊢[PRAAx] le (S * U χ) (V χ) ⋏ le (V χ) (S * U χ + pred S * (L * B)) := by
    have mass : Γ ⊢[PRAAx] perWindow χ s N q t ≐ L * B :=
      (congrAp2 (sumF (offB (perB χ))) hN (.eqRefl _)).eqTrans
        ((per_window_block χ s L q t hq).eqTrans (congrMul (.eqRefl _) e))
    have h := dyadic_window_precision χ q t s N K r a b hb
    exact .andI h.andE₁ (le_congr (.eqRefl _) (congrAdd (.eqRefl _) (congrMul (.eqRefl _) mass)) h.andE₂)
  have p := row P hm
  have m := row M (.eqRefl _)
  have err : Γ ⊢[PRAAx] le (absd (V P + S * U M) (V M + S * U P)) (pred S * (L * B)) :=
    AbsDiff.absd_le (by ipra_le sl p.andE₂ + sl m.andE₁) (by ipra_le sl m.andE₂ + sl p.andE₁)
  have cap : Γ ⊢[PRAAx] le (two * L * (L * B)) (pw two K) :=
    le_trans (le_congr (by ipra_ring) (congrMul (.eqRefl L) hN.eqSymm)
      (mul_le_mul_left L (mul_le_mul_right L hB))) hK
  exact le_trans (mul_le_mul_left _ err) (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (pred S) cap))

/-- A count-based tail estimate at exponent one, normalized at `N = qL`. -/
theorem dyadic_count_tail_at_one {q B L K N X : PTm k} (hB : Γ ⊢[PRAAx] le (two * B) q)
    (hN : Γ ⊢[PRAAx] N ≐ q * L) (h : Γ ⊢[PRAAx] le X (B * rootWeight K one one (succ N))) :
    Γ ⊢[PRAAx] le (two * L * X) (pw two K) := by
  let w := rootWeight K one one (succ N)
  have bound : Γ ⊢[PRAAx] le (succ N * w) (pw two K) :=
    le_congr (congrMul (.eqRefl _) (root_weight_at_one K N).eqSymm) (.eqRefl _)
      (Division.mul_quo_le (x := pw two K) (Common.succ_pos N))
  have size := le_trans (mul_le_mul_right L hB) (le_congr hN (.eqRefl _) (le_succ_self N))
  exact le_trans (mul_le_mul_left _ h) (le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_right w size)) bound)

/-- Combine a tail at the finer precision and a refinement at the original cutoff.
At `r = 0` the refinement contributes zero. -/
theorem dyadic_join_errors {a b c d x y L K r : PTm k}
    (tail : Γ ⊢[PRAAx] le (L * absd (a + d) (b + c)) (pw two (K + r)))
    (round : Γ ⊢[PRAAx] le (L * absd (c + y) (d + x)) (pred (pw two r) * pw two K)) :
    Γ ⊢[PRAAx] le (L * absd (a + y) (b + x) + pw two K) (two * pw two (K + r)) := by
  have triangle := absd_pair_triangle (Γ := Γ) a b c d x y
  have pos := Common.pos_of_one_le (pw_one_le (Γ := Γ) Common.one_le_two r)
  have e : Γ ⊢[PRAAx] pred (pw two r) * pw two K + pw two K ≐ pw two (K + r) :=
    (succ_mul _ _).eqSymm.eqTrans ((congrMul pos.eqSymm (.eqRefl _)).eqTrans
      ((mul_comm _ _).eqTrans (pw_add _ _ _).eqSymm))
  ipra_le sl tail + sl round + 𝔞 L * sl triangle with natEq e

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
