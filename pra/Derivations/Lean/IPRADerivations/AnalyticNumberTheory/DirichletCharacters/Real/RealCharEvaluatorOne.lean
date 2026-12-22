import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.Real.QuadraticSmoothingReciprocal
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.CharacterTableWindows
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.DyadicCharacterWindows
import IPRADerivations.AnalyticNumberTheory.Riemann.ProductBounds
import IPRADerivations.Foundations.DyadicGain
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSum

/-!
# The dyadic real-character evaluator at one

The compiled root weight at exponent one is ordinary integer division. Factorial
clearing compares the rounded table with the exact finite reciprocal row, using
one unit of dyadic rounding error per summand. At any cutoff `N` and
precision `K`, `real_one_table_margin_with_rounding` transfers a lower
bound on the reciprocal sum with a loss of at most `N/2^K`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum (fact_quo)
open LeanProofs.IPRA.Foundations.DyadicGain (clog clog_spec
  boundedClog bounded_clog_spec bounded_clog_least bounded_clog_eq clog_le_of_le_pw)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd)

variable {k : Nat} {Γ : List (Fm PTm k)}

local notation "𝔞" a:max => Groth.ι (Q.mk _ a)

private theorem floor_cross (K i N : PTm k) (hi : Γ ⊢[PRAAx] lt i N) :
    let D := pw two K
    let F := fact N
    let W := rootWeight K one one (succ i)
    let H := quo F (succ i)
    Γ ⊢[PRAAx] le (F * W) (D * H) ⋏ le (D * H) (F * W + F) := by
  intro D F W
  let n := succ i; let H := quo F n; let R := quo D n
  have h := natEq (fact_quo hi)
  have hw := natEq (root_weight_at_one (Γ := Γ) K i)
  exact .andI
    (le_congr ((mul_comm (n * R) H).eqTrans (by ipra_lc [R, H, n, F, W, D] -𝔞 R * h - 𝔞 F * hw)) (.eqRefl _)
      (mul_le_mul_right H (Division.mul_quo_le (x := D) (Common.succ_pos i))))
    (le_congr (mul_comm H D) (by ipra_lc [R, H, n, F, W, D] -𝔞 (succ R) * h - 𝔞 F * hw)
      (mul_le_mul_left H (le_of_lt (Division.lt_mul_succ_quo (x := D) (Common.succ_pos i)))))

/-- The table parameter for the compiled evaluator at exponent one. -/
abbrev oneWeightParam (K : PTm k) : PTm k := pairT K (pairT one one)

/-- Both signed parts of the compiled dyadic table at exponent one. -/
def realOneTable (χp χm : PTm 2) (N q K t : PTm k) : ZT k :=
  ⟨evP (tabB rwG) (zero : PTm 2) χp χm q (tabPar N q (oneWeightParam K)) t,
    evM (tabB rwG) (zero : PTm 2) χp χm q (tabPar N q (oneWeightParam K)) t⟩

/-- A signed table summand at one reads the periodic character times the compiled root weight. -/
theorem real_one_table_series_at (χ : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q) (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) (i K : PTm k) :
    Γ ⊢[PRAAx] inst2 (tabSerB rwG χ) i (pairT q (pairT (oneWeightParam K) t)) ≐
      inst2 (perB χ) (succ i) (pairT q t) * rootWeight K one one (succ i) :=
  (table_series_at χ rwG i q (oneWeightParam K) t (evaluator_support_at χ hq hu _)).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (perB_at χ (succ i) q t).eqSymm (rwG_at K one one (succ i))))

private theorem row_rounding (χ χ' : PTm 2) {N q K t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χ (var 0) (Syn.shift t) + inst2 χ' (var 0) (Syn.shift t)) one))
    (hu : Γ ⊢[PRAAx] charCarriesUnits χ q t) :
    let D := pw two K
    let F := fact N
    let T := ap2 (sumF (reciprocalCharacterBody χ)) N (pairT N (pairT q t))
    let U := ap2 (sumF (tabSerB rwG χ)) N (pairT q (pairT (oneWeightParam K) t))
    Γ ⊢[PRAAx] le (F * U) (D * T) ⋏ le (D * T) (F * U + F * N) := by
  intro D F
  let names := pairT q (pairT (oneWeightParam K) t)
  let recip := pairT N (pairT q t)
  have point : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      (le (Syn.shift F * inst2 (tabSerB rwG χ) (var 0) (Syn.shift names))
          (Syn.shift D * inst2 (reciprocalCharacterBody χ) (var 0) (Syn.shift recip)) ⋏
        le (Syn.shift D * inst2 (reciprocalCharacterBody χ) (var 0) (Syn.shift recip))
          (Syn.shift F * inst2 (tabSerB rwG χ) (var 0) (Syn.shift names) + Syn.shift F))) := by
    refine .allI (.impI ?_)
    let N' := Syn.shift N; let K' := Syn.shift K; let q' := Syn.shift q; let t' := Syn.shift t
    let Ctx := lt (var 0) N' :: Γ.map Fm.shift
    let i : PTm (k + 1) := var 0
    let a := inst2 (perB χ) (succ i) (pairT q' t')
    let W := rootWeight K' one one (succ i)
    let H := quo (fact N') (succ i)
    have atBound := floor_cross (Γ := Ctx) K' i N' Prf.hyp0
    have ha : Ctx ⊢[PRAAx] le a one := le_trans (le_add_right _ _)
      (real_periodic_bound_at (Γ := Ctx) χ χ' (Order.shift_one_le hq).wk (etl_shift_bound χ χ' hb).wk (succ i))
    have eS := (congrMul (.eqRefl (fact N'))
      (real_one_table_series_at (Γ := Ctx) χ (Order.shift_one_le hq).wk (shift_char_carries_units χ hu).wk i K')).eqTrans
      (show Ctx ⊢[PRAAx] fact N' * (a * W) ≐ a * (fact N' * W) by ipra_ring)
    have eT := (congrMul (.eqRefl (pw two K')) (reciprocal_character_at (Γ := Ctx) χ i N' (pairT q' t'))).eqTrans
      (show Ctx ⊢[PRAAx] pw two K' * (a * H) ≐ a * (pw two K' * H) by ipra_ring)
    simp only [names, recip, oneWeightParam, shift_pairT,
      show Syn.shift F = fact N' by simp [Syn.shift, F, N', fact],
      show Syn.shift D = pw two K' by simp [Syn.shift, D, K', pw, two],
      show Syn.shift (one : PTm k) = one by simp [Syn.shift]]
    exact .andI (le_congr eS.eqSymm eT.eqSymm (mul_le_mul_left a atBound.andE₁))
      (le_congr eT.eqSymm (congrAdd eS.eqSymm (.eqRefl _))
        (le_trans (mul_le_mul_left a atBound.andE₂)
          (le_congr (mul_add _ _ _).eqSymm (.eqRefl _)
            (add_le_add_left _ (le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ ha))))))
  have lo := sum_scaled_le_weighted_pair (tabSerB rwG χ) (reciprocalCharacterBody χ) (var 1 : PTm 2)
    F D zero names recip one N (.allI (.impI (by
      refine le_congr (.eqRefl _) ?_ (Prf.impE point.allOpen.wk Prf.hyp0).andE₁
      simp only [show Syn.shift (zero : PTm k) = zero by simp [Syn.shift]]
      exact ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)).eqSymm)))
  have hi := sum_scaled_le_weighted_pair (reciprocalCharacterBody χ) (tabSerB rwG χ) (var 1 : PTm 2)
    D F F recip names one N (.allI (.impI (by
      refine le_congr (.eqRefl _) ?_ (Prf.impE point.allOpen.wk Prf.hyp0).andE₂
      simp only [inst2, Syn.subst_var, Matrix.cons_val_one, Syn.shift, ConciseIPRA.PTm.subst_zero,
        ConciseIPRA.PTm.subst_succ]
      exact congrAdd (.eqRefl _) (Common.mul_one_right _).eqSymm)))
  exact .andI
    (le_congr (.eqRefl _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)) lo)
    (le_congr (.eqRefl _) (congrAdd (.eqRefl _)
      ((congrMul (.eqRefl _) (sum_const_param N one)).eqTrans
        (congrMul (.eqRefl _) (Common.mul_one_right _)))) hi)

/-- The cutoff `64q²` used for the fixed reciprocal margin. -/
abbrev realOneCutoff (q : PTm k) : PTm k := num 64 * (q * q)

/-- A sufficient dyadic precision of `12 + 3(1 + ⌊log₂ q⌋)` bits for `q ≥ 1`. -/
abbrev realOnePrecision (q : PTm k) : PTm k :=
  let L := succ (blog q)
  (num 6 + num 6) + (L + (L + L))

/-- A cutoff `C L²` with `C = 2^e` needs at most `6 + e + 3b` bits for
the rounding budget `1/(64L)` whenever `L ≤ 2^b`. -/
theorem real_one_precision_of_bound {L b C e : PTm k}
    (h : Γ ⊢[PRAAx] le L (pw two b)) (hc : Γ ⊢[PRAAx] pw two e ≐ C) :
    Γ ⊢[PRAAx] le (num 64 * L * (C * (L * L))) (pw two ((num 6 + e) + (b + (b + b)))) := by
  have scale := (pw_add (Γ := Γ) two (num 6 + e) (b + (b + b))).eqTrans
    (congrMul ((pw_add two (num 6) e).eqTrans (congrMul (pw_numeral 2 6) hc))
      ((pw_add two b (b + b)).eqTrans (congrMul (.eqRefl _) (pw_add two b b))))
  exact le_congr (by ipra_ring) scale.eqSymm (mul_le_mul_left (num 64 * C) (Common.mul_le_mul h (sq_le_sq h)))

/-- At this precision rounding at most one unit per term contributes at most
(1/(64q)) to the error of the signed table at the fixed cutoff. -/
theorem real_one_precision (q : PTm k) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 64 * q * realOneCutoff q) (pw two (realOnePrecision q)) :=
  real_one_precision_of_bound (le_pw_blog hq) (pw_numeral 2 6)

/-- The first cutoff allowed by the smoothing estimate at scale `L`. -/
abbrev realOneCountCutoff (L : PTm k) : PTm k := num 4 * (L * L)

/-- `8 + 3⌈log₂ L⌉` bits suffice to cover `64L · 4L²`. -/
abbrev realOneCountBudget (L : PTm k) : PTm k :=
  let b := clog L
  (num 6 + num 2) + (b + (b + b))

/-- Use the least precision meeting the rounding budget. The search
for `⌈log₂(256L³)⌉` need only inspect exponents through `8 + 3⌈log₂ L⌉`. -/
abbrev realOneCountPrecision (L : PTm k) : PTm k :=
  boundedClog (num 64 * L * realOneCountCutoff L) (realOneCountBudget L)

theorem real_one_count_precision (L : PTm k) :
    Γ ⊢[PRAAx] le (num 64 * L * realOneCountCutoff L) (pw two (realOneCountPrecision L)) ⋏
      le (realOneCountPrecision L) (realOneCountBudget L) :=
  bounded_clog_spec _ _ (real_one_precision_of_bound (clog_spec L).andE₁ (pw_numeral 2 2))

/-- The shorter search computes the full ceiling logarithm of the rounding cost. -/
theorem real_one_count_precision_eq (L : PTm k) :
    Γ ⊢[PRAAx] realOneCountPrecision L ≐ clog (num 64 * L * realOneCountCutoff L) :=
  bounded_clog_eq (B := realOneCountBudget L)
    (real_one_precision_of_bound (clog_spec L).andE₁ (pw_numeral 2 2))

/-- A smaller precision cannot meet this uniform rounding budget. -/
theorem real_one_count_precision_min {L K : PTm k} (h : Γ ⊢[PRAAx] lt K (realOneCountPrecision L)) :
    Γ ⊢[PRAAx] lt (pw two K) (num 64 * L * realOneCountCutoff L) :=
  bounded_clog_least (B := realOneCountBudget L) h

/-- For scales at most the modulus, the shorter schedule uses
at most one sixteenth of the terms and saves at least four bits. -/
theorem real_one_count_savings {L q : PTm k} (hL : Γ ⊢[PRAAx] le L q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 16 * realOneCountCutoff L) (realOneCutoff q) ⋏
      le (num 4 + realOneCountPrecision L) (realOnePrecision q) := by
  have bits := clog_le_of_le_pw (le_trans hL (le_pw_blog hq))
  refine .andI (le_congr (by dsimp only [realOneCountCutoff]; ipra_ring) (.eqRefl _)
    (mul_le_mul_left (num 64) (sq_le_sq hL))) ?_
  refine le_trans (add_le_add_left (num 4) (real_one_count_precision L).andE₂) ?_
  exact le_congr (by dsimp only [realOneCountBudget]; ipra_ring) (.eqRefl _)
    (add_le_add_left (num 6 + num 6) (add_le_add₂ bits (add_le_add₂ bits bits)))

/-- The signed table value agrees with the finite reciprocal value
within (N/2^K). The comparison uses only natural numbers after clearing
(N!) and (2^K). -/
theorem real_one_table_rounding (χp χm : PTm 2) {N q K t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t) :
    let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
    let U := realOneTable χp χm N q K t
    let F := fact N
    let D := pw two K
    Γ ⊢[PRAAx] le (absd (F * U.pos + D * T.neg) (D * T.pos + F * U.neg)) (F * N) := by
  intro T U F D
  have hp := row_rounding χp χm (K := K) (N := N) hq hb hup
  have hm := row_rounding χm χp (K := K) (N := N) hq
    (.allI (.impI (le_congr (add_comm _ _) (.eqRefl _) (Prf.impE hb.allOpen.wk Prf.hyp0)))) hum
  have ev := tab_eval rwG χp χm (N := N) (y := oneWeightParam K) (t := t) hq
  have p := congrMul (.eqRefl F) ev.andE₁
  have m := congrMul (.eqRefl F) ev.andE₂
  exact AbsDiff.absd_le
    (le_congr (congrAdd p.eqSymm (.eqRefl _))
      ((congrAdd (.eqRefl _) (congrAdd m.eqSymm (.eqRefl _))).eqTrans
        (show Γ ⊢[PRAAx] D * T.pos + (F * U.neg + F * N) ≐ (D * T.pos + F * U.neg) + F * N by ipra_ring))
      (add_le_add₂ hp.andE₁ hm.andE₂))
    (le_congr (congrAdd (.eqRefl _) m.eqSymm)
      ((congrAdd (congrAdd p.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
        (show Γ ⊢[PRAAx] (F * U.pos + F * N) + D * T.neg ≐ (F * U.pos + D * T.neg) + F * N by ipra_ring))
      (add_le_add₂ hp.andE₂ hm.andE₁))

/-- At any cutoff and precision, a lower bound `A/C` on the exact reciprocal sum
gives `A/C − N/2^K` on the compiled signed table for positive `C`.
In particular `C = 8L` need not be tied to the modulus. -/
theorem real_one_table_margin_with_rounding (χp χm : PTm 2) (N K A C : PTm k) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (hT : let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
      Γ ⊢[PRAAx] le (A * fact N + C * T.neg) (C * T.pos)) :
    let U := realOneTable χp χm N q K t
    Γ ⊢[PRAAx] le (A * pw two K + C * U.neg) (C * U.pos + C * N) :=
  transfer_margin_with_rounding A C (fact N) (pw two K) N
    ((reciprocalCharacter χp χm).sum N (pairT N (pairT q t))) (realOneTable χp χm N q K t)
    (Primes.fact_pos N) hT (real_one_table_rounding χp χm (N := N) (K := K) hq hb hup hum)

/-- Balance the rounding and tail estimates at `16XL²`. At every cutoff
from `4L²`, a signed reciprocal margin of `3/(8L)` then loses at most
`1/(8XL)` for a sufficiently fine dyadic table. -/
theorem real_one_uniform_margin (χp χm : PTm 2) {q t L M K X : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (hm : Γ ⊢[PRAAx] ap2 (sumF χp) q t ≐ ap2 (sumF χm) q t)
    (hL : Γ ⊢[PRAAx] le (ap2 (sumF χm) q t) L)
    (hX : Γ ⊢[PRAAx] le one X) (hM : Γ ⊢[PRAAx] le (realOneCountCutoff L) M)
    (hK : Γ ⊢[PRAAx] le (num 64 * L * realOneCountCutoff L * (X*X)) (pw two K))
    (hT : ∀ Y, (Γ ⊢[PRAAx] le (realOneCountCutoff L) Y) →
      let T := (reciprocalCharacter χp χm).sum Y (pairT Y (pairT q t))
      Γ ⊢[PRAAx] le (num 3 * fact Y + num 8 * L * T.neg) (num 8 * L * T.pos)) :
    let V := realOneTable χp χm M q K t
    Γ ⊢[PRAAx] le (num 3 * X * pw two K + num 8 * (X*L) * V.neg)
      (num 8 * (X*L) * V.pos + pw two K) := by
  intro V
  let N := two * L * (num 8 * (X*L))
  have cost : Γ ⊢[PRAAx] le (num 16 * (X*L) * N) (pw two K) :=
    le_congr (by dsimp only [N, realOneCountCutoff]; ipra_ring) (.eqRefl _) hK
  have cut : Γ ⊢[PRAAx] le (realOneCountCutoff L) N :=
    le_congr (.eqRefl _) (by dsimp only [N]; ipra_ring)
      (mul_le_mul_right (L*L) (le_trans (show _ ⊢[PRAAx] le (num 4) (num 16 * one) by ipra_le 12)
        (mul_le_mul_left (num 16) hX)))
  have lower := fun Y hY => real_one_table_margin_with_rounding χp χm Y K (num 3) (num 8 * L)
    hq hb hup hum (hT Y hY)
  ipra_rcases le_total M N as small | large with [cost]
  · have base := (lower M hM).wk (ψ := le M N)
    have full := le_trans (mul_le_mul_left (num 16 * (X*L)) small) cost
    ipra_le 𝔞 X * sl base + 8 * 𝔞 (X*L) * 𝔞 M + sl full
  · let U := realOneTable χp χm N q K t
    have base := (lower N cut).wk (ψ := le N M)
    have dist : (le N M :: Γ) ⊢[PRAAx]
        le (two * (num 8 * (X*L)) * absd (V.pos + U.neg) (V.neg + U.pos)) (pw two K) :=
      dyadic_count_tail_at_one (mul_le_mul_left two hL.wk) (.eqRefl N)
        (le_congr (.eqRefl _) (congrMul (.eqRefl _) (rwG_at K one one (succ N)))
          (real_table_cauchy_count χp χm rwG (oneWeightParam K) hq.wk hup.wk hum.wk hm.wk
            (rwG_anti _) large))
    have side := AbsDiff.le_absd_r (Γ := le N M :: Γ) (V.pos + U.neg) (V.neg + U.pos)
    apply Common.mul_cancel_le Common.one_le_two
    ipra_le 2 * 𝔞 X * sl base + 16 * 𝔞 (X*L) * sl side + sl cost + sl dist

/-- At `X = 1`, the balanced margin simplifies to `1/(4L)`. -/
theorem real_one_quarter_margin {L K : PTm k} (V : ZT k)
    (h : Γ ⊢[PRAAx] le (num 3 * one * pw two K + num 8 * (one*L) * V.neg)
      (num 8 * (one*L) * V.pos + pw two K)) :
    Γ ⊢[PRAAx] le (pw two K + num 4 * L * V.neg) (num 4 * L * V.pos) := by
  apply Common.mul_cancel_le Common.one_le_two
  ipra_le sl h

/-- The count-based precision covers the uniform budget at `X = 1`. -/
theorem real_one_later_budget {L K : PTm k} (h : Γ ⊢[PRAAx] le (realOneCountPrecision L) K) :
    Γ ⊢[PRAAx] le (num 64 * L * realOneCountCutoff L * (one*one)) (pw two K) :=
  le_congr (by ipra_ring) (.eqRefl _)
    (le_trans (real_one_count_precision L).andE₁ (pw_le_pw_exp Common.one_le_two h))

/-- Transfer a checked exact reciprocal margin directly to the compiled signed
table, using the fixed cutoff and the proved sufficient dyadic precision. -/
theorem real_one_table_margin_from_exact (χp χm : PTm 2) {q t : PTm k}
    (hq : Γ ⊢[PRAAx] le one q)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (hT : let N := realOneCutoff q
      let T := (reciprocalCharacter χp χm).sum N (pairT N (pairT q t))
      Γ ⊢[PRAAx] le (num 3 * fact N + num 8 * q * T.neg) (num 8 * q * T.pos)) :
    let K := realOnePrecision q
    let U := realOneTable χp χm (realOneCutoff q) q K t
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) := by
  intro K U
  exact reciprocal_margin_after_rounding U
    (real_one_table_margin_with_rounding χp χm (realOneCutoff q) K (num 3) (num 8 * q) hq hb hup hum hT)
    (real_one_precision q hq)

/-- The fixed evaluator cutoff is beyond the minimum cutoff of quadratic smoothing. -/
theorem real_one_cutoff_ge (q : PTm k) :
    Γ ⊢[PRAAx] le (num 4 * (q * q)) (realOneCutoff q) :=
  mul_le_mul_right (q * q) (le_of_eq_add (d := num 60) (by ipra_ring))

/-- The same-precision tail budget (2q w_{N+1}/2^K) is at most (2/(64q))
at the fixed cutoff. The receiver allows (4/(64q)) for the tail. -/
theorem real_one_tail_budget (q K : PTm k) :
    Γ ⊢[PRAAx] le
      (num 64 * q * (two * q * rootWeight K one one (succ (realOneCutoff q))))
      (two * pw two K) :=
  let N := realOneCutoff q
  le_congr (by dsimp only [N, realOneCutoff]; ipra_ring) (.eqRefl _) (mul_le_mul_left two
    (le_trans (mul_le_mul_right (rootWeight K one one (succ N)) (le_succ_self N))
      (le_congr (congrMul (.eqRefl _) (root_weight_at_one (Γ := Γ) K N).eqSymm) (.eqRefl _)
        (Division.mul_quo_le (x := pw two K) (Common.succ_pos N)))))

/-- At the fixed Z1 cutoff and precision, the compiled signed table has value
at least (23/(64q)). This leaves (18/(64q)) after subtracting the
receiver's full enclosure radius (5/(64q)). -/
theorem real_one_table_margin (χp χm : PTm 2) {u q t : PTm k}
    (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] realCharMulP χp χm q t) (hm : Γ ⊢[PRAAx] realCharMulM χp χm q t)
    (hb : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift q) ⟶
      le (inst2 χp (var 0) (Syn.shift t) + inst2 χm (var 0) (Syn.shift t)) one))
    (hup : Γ ⊢[PRAAx] charCarriesUnits χp q t) (hum : Γ ⊢[PRAAx] charCarriesUnits χm q t)
    (h1P : Γ ⊢[PRAAx] inst2 χp (rem one q) t ≐ one) (h1M : Γ ⊢[PRAAx] inst2 χm (rem one q) t ≐ zero)
    (hu : Γ ⊢[PRAAx] gcd u q ≐ one) (huq : Γ ⊢[PRAAx] lt u q)
    (huP : Γ ⊢[PRAAx] inst2 χp u t ≐ zero) (huM : Γ ⊢[PRAAx] inst2 χm u t ≐ one) :
    let K := realOnePrecision q
    let U := realOneTable χp χm (realOneCutoff q) q K t
    Γ ⊢[PRAAx] le (num 23 * pw two K + num 64 * q * U.neg) (num 64 * q * U.pos) :=
  real_one_table_margin_from_exact χp χm (le_trans Common.one_le_two hq) hb hup hum
    (real_char_finite_reciprocal_margin χp χm hq hp hm hb h1P h1M hu huq huP huM (real_one_cutoff_ge q))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
