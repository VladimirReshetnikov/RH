import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.WeightedValuationSums
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEndpointFloor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeLogarithmColumn
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmProductSum
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrimeProductRate
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Two-sided harmonic-logarithm weighted valuation bounds

Connects `WeightedValuationSums` (`exponentSum`, `weightedExponentSum`, `weightedValSum`)
with `HarmonicLower.endpoint_floor`, `TerminalGainWeight.column`, and
`RationalLogarithmRate.under`:

1. `harmonicLogWeight`, `harmonicValSum`, `harmonicExponentSum`, and `valSum`, with
   substitution/reading laws and direct bridges to `TerminalGainWeight.column B L`.
2. Algebraic and elementary bounds on `harmonicValSum` (no horizon assumption on `L`/`F`):
   congruence, `one`, `mul`, `pow`, `power_product`, `mono_of_dvd`, `product`,
   `lower_of_primewiseDvd`, `stabilizes_of_below`, `logNum_two_mul_{exponentSum,valSum}_le`,
   and `endpoint_valSum_le_harmonicValSum`.
3. Two-sided `RationalLogarithmRate.under` and binary-exponent ceiling bounds at horizon
   `L ≥ B * N` (no `L ≥ B * m` needed): `under_reciprocal_R`, `under_reciprocal_of_pos`,
   `under_R_harmonic`, `under_smooth_of_below`, `under_smooth_absorbed_of_below`,
   `harmonicValSum_le_of_le_two_pow`, and `harmonicValSum_lower_of_two_pow_le_R`.

Placed strictly outside `GRH/` with zero `GRH/` direct or transitive imports. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (harmonicUpper under under_congr under_one under_mono under_weaken power
   change_scale under_product_sum under_compare under_nat_harmonic
   under_reciprocal_harmonic)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector
  (R R_pos fB inst2_fB f_zero inv_all subst_val reconstruct_of_below)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialSupport (below)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicBound (logNum subst_logNum)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid (scalarAt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainWeight (column column_reads log)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (S_mono)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLower (endpoint_floor)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimePowerProduct (product)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val isP isP_01 prime_of_isP)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedValuationSums
  (exponentBody exponentBody_at exponentSum primewiseDvd weightedExponentBody
   weightedExponentBody_at weightedExponentSum weightedValBody weightedValBody_at
   weightedValSum subst_exponentSum subst_weightedExponentSum subst_weightedValSum
   weightedValSum_congr_arg weightedValSum_one weightedValSum_mul weightedValSum_pow
   weightedValSum_mono_of_dvd weightedValSum_product weightedValSum_lower_of_primewiseDvd
   weightedValSum_stabilizes_of_below)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scalarAt_var0 (t : PTm 1) : scalarAt t (var 0) = t := by
  unfold scalarAt
  have h : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    exact congrArg var (Subsingleton.elim 0 i)
  rw [h, Syn.subst_id]

private theorem mul3_zero_left {a b c : PTm n} (ha : Γ ⊢[PRAAx] a ≐ zero) :
    Γ ⊢[PRAAx] a * b * c ≐ zero :=
  (congrMul (mul_eq_zero_of_left ha) (.eqRefl c)).eqTrans (zero_mul c)

private theorem inst2_zero_eq (p y : PTm n) : inst2 (zero : PTm 2) p y = zero := by
  simp [inst2, zero]; funext i; exact i.elim0

private theorem sum_zero_body (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (zero : PTm 2)) N x ≐ zero := by
  ipra_induct N using []
  · exact sum_zero _ _
  · ipra_step [ih]
    ipra_scope j sh Δ shifting [x]
    have hs := sum_succ' (Γ := Δ) (zero : PTm 2) j x'
    have h0 : inst2 (zero : PTm 2) j x' = zero := by
      simp [inst2, zero]; funext i; exact i.elim0
    rw [h0] at hs
    exact hs.eqTrans ((congrAdd ih (.eqRefl zero)).eqTrans (add_zero zero))

private theorem le_of_zle_neg_ofNat {a b : PTm n}
    (h : Γ ⊢[PRAAx] zle (- (- ZT.ofNat a)) (ZT.ofNat b)) :
    Γ ⊢[PRAAx] le a b :=
  le_congr (add_zero a) (add_zero b) h

-- ============================================================================
-- Section 1: Definitions, substitution/reading laws, and `column` bridge
-- ============================================================================

/-- Binary harmonic-logarithm weight `logNum B F p`, packing `(B, F)` in slot `1`. -/
def harmonicLogWeight : PTm 2 :=
  logNum (fstT (var 1)) (sndT (var 1)) (var 0)

/-- `∑_{p<N} [p prime] · v_p(m) · logNum B F p`. -/
def harmonicValSum (B F N m : PTm n) : PTm n :=
  weightedValSum harmonicLogWeight N m (pairT B F)

/-- `∑_{p<N} [p prime] · f(p, x) · logNum B F p`. -/
def harmonicExponentSum (B F : PTm n) (f : PTm 2) (N x : PTm n) : PTm n :=
  weightedExponentSum f harmonicLogWeight N x (pairT B F)

/-- `∑_{p<N} [p prime] · v_p(m)`. -/
def valSum (N m : PTm n) : PTm n :=
  exponentSum (val (var 0) (var 1)) N m

@[simp] theorem subst_harmonicValSum {k : ℕ} (σ : Fin n → PTm k) (B F N m : PTm n) :
    Syn.subst σ (harmonicValSum B F N m) =
      harmonicValSum (Syn.subst σ B) (Syn.subst σ F) (Syn.subst σ N) (Syn.subst σ m) := by
  simp only [harmonicValSum, subst_weightedValSum, subst_pairT]

@[simp] theorem subst_harmonicExponentSum {k : ℕ} (σ : Fin n → PTm k)
    (B F : PTm n) (f : PTm 2) (N x : PTm n) :
    Syn.subst σ (harmonicExponentSum B F f N x) =
      harmonicExponentSum (Syn.subst σ B) (Syn.subst σ F) f (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [harmonicExponentSum, subst_weightedExponentSum, subst_pairT]

@[simp] theorem subst_valSum {k : ℕ} (σ : Fin n → PTm k) (N m : PTm n) :
    Syn.subst σ (valSum N m) = valSum (Syn.subst σ N) (Syn.subst σ m) := by
  simp only [valSum, subst_exponentSum]

theorem harmonicLogWeight_at (p B F : PTm n) :
    Γ ⊢[PRAAx] inst2 harmonicLogWeight p (pairT B F) ≐ logNum B F p := by
  have heq : inst2 harmonicLogWeight p (pairT B F) =
      logNum (fstT (pairT B F)) (sndT (pairT B F)) p := by
    simp only [harmonicLogWeight, inst2, subst_logNum, subst_fstT, subst_sndT,
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hf := fst_pair (Γ := Γ) B F
  have hs := snd_pair (Γ := Γ) B F
  exact congrMonus
    (congrAp2 (sumF hB) (congrMul hf (.eqRefl p)) hs)
    (congrAp2 (sumF hB) hf hs)

private theorem mul_val_log_eq (i m B L : PTm n) :
    Γ ⊢[PRAAx] val i m * log B L i ≐ isP i * val i m * logNum B (fact L) i := by
  ipra_cases isP_01 i as [hz, ho] with []
  · have hl : _ ⊢[PRAAx] val i m * (isP i * logNum B (fact L) i) ≐ zero :=
      (congrMul (.eqRefl _) (mul_eq_zero_of_left hz)).eqTrans (mul_zero _)
    have hr : _ ⊢[PRAAx] isP i * val i m * logNum B (fact L) i ≐ zero :=
      (congrMul (mul_eq_zero_of_left hz) (.eqRefl _)).eqTrans (zero_mul _)
    exact hl.eqTrans hr.eqSymm
  · have h1 : _ ⊢[PRAAx] val i m * (isP i * logNum B (fact L) i) ≐ val i m * logNum B (fact L) i :=
      congrMul (.eqRefl _) ((congrMul ho (.eqRefl _)).eqTrans (one_mul _))
    have h2 : _ ⊢[PRAAx] isP i * val i m * logNum B (fact L) i ≐ val i m * logNum B (fact L) i :=
      congrMul ((congrMul ho (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)
    exact h1.eqTrans h2.eqSymm

theorem column_val_sum_eq {Δ : List (Fm PTm 1)} (B L N m : PTm 1) :
    Δ ⊢[PRAAx] ap2 (sumF (val (var 0) (Syn.shift m) * column B L)) N (var 0) ≐
      harmonicValSum B (fact L) N m := by
  have hcol := column_reads (Γ := Δ) B L N (var 0)
  rw [scalarAt_var0, scalarAt_var0] at hcol
  have h1 : Δ ⊢[PRAAx]
      ap2 (sumF (val (var 0) (Syn.shift m) * column B L)) N (var 0) ≐
      ap2 (sumF (weightedValBody harmonicLogWeight)) N (pairT m (pairT B (fact L))) := by
    apply sum_congr_bounded
    ipra_enter [hi]
    let Δ' : List (Fm PTm 2) := lt (var 0) (Syn.shift N) :: Δ.map Fm.shift
    have hread : Δ' ⊢[PRAAx] inst2 (column B L) (var 0) (var 1) ≐
        log (Syn.shift B) (Syn.shift L) (var 0) :=
      hcol.allOpen.wk.impE hi
    have heq : inst2 (val (var 0) (Syn.shift m) * column B L) (var 0) (var 1) =
        val (var 0) (Syn.shift m) * inst2 (column B L) (var 0) (var 1) := by
      rw [inst2_vars, inst2_vars]
    have hlt : Δ' ⊢[PRAAx]
        inst2 (val (var 0) (Syn.shift m) * column B L) (var 0) (var 1) ≐
        val (var 0) (Syn.shift m) * log (Syn.shift B) (Syn.shift L) (var 0) := by
      rw [heq]
      exact congrMul (.eqRefl _) hread
    have hmid := mul_val_log_eq (Γ := Δ') (var 0) (Syn.shift m) (Syn.shift B) (Syn.shift L)
    have hfact_sh : Syn.shift (fact L) = fact (Syn.shift L) := by
      simp [Syn.shift, fact, subst_ap2]
    have hrt : Δ' ⊢[PRAAx]
        inst2 (weightedValBody harmonicLogWeight) (var 0)
          (pairT (Syn.shift m) (pairT (Syn.shift B) (Syn.shift (fact L)))) ≐
        isP (var 0) * val (var 0) (Syn.shift m) * logNum (Syn.shift B) (Syn.shift (fact L)) (var 0) :=
      (weightedValBody_at (Γ := Δ') harmonicLogWeight (var 0) (Syn.shift m)
        (pairT (Syn.shift B) (Syn.shift (fact L)))).eqTrans
        (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Δ') (var 0) (Syn.shift B) (Syn.shift (fact L))))
    rw [hfact_sh] at hrt
    exact hlt.eqTrans (hmid.eqTrans hrt.eqSymm)
  simpa only [harmonicValSum, weightedValSum] using h1

theorem column_linear_val_sum_eq {Δ : List (Fm PTm 1)} (B L N a b m₁ m₂ : PTm 1) :
    Δ ⊢[PRAAx]
      ap2 (sumF ((Syn.shift a * val (var 0) (Syn.shift m₁) +
                  Syn.shift b * val (var 0) (Syn.shift m₂)) * column B L)) N (var 0) ≐
      a * harmonicValSum B (fact L) N m₁ + b * harmonicValSum B (fact L) N m₂ := by
  have hs1 := column_val_sum_eq (Δ := Δ) B L N m₁
  have hs2 := column_val_sum_eq (Δ := Δ) B L N m₂
  have hlin : Δ ⊢[PRAAx]
      ap2 (sumF ((Syn.shift a * val (var 0) (Syn.shift m₁) +
                  Syn.shift b * val (var 0) (Syn.shift m₂)) * column B L)) N (var 0) ≐
      a * ap2 (sumF (val (var 0) (Syn.shift m₁) * column B L)) N (var 0) +
      b * ap2 (sumF (val (var 0) (Syn.shift m₂) * column B L)) N (var 0) := by
    ipra_sum_lin on N [_hi]
    simp only [inst2_vars]
    ipra_ring
  exact hlin.eqTrans (congrAdd (congrMul (.eqRefl a) hs1) (congrMul (.eqRefl b) hs2))

-- ============================================================================
-- Section 2: Algebraic and elementary bounds on `harmonicValSum`
-- ============================================================================

theorem harmonicValSum_congr_arg {B F N m₁ m₂ : PTm n} (hm : Γ ⊢[PRAAx] m₁ ≐ m₂) :
    Γ ⊢[PRAAx] harmonicValSum B F N m₁ ≐ harmonicValSum B F N m₂ :=
  weightedValSum_congr_arg hm

theorem harmonicValSum_one (B F N : PTm n) :
    Γ ⊢[PRAAx] harmonicValSum B F N one ≐ zero :=
  weightedValSum_one harmonicLogWeight N (pairT B F)

theorem harmonicValSum_mul (B F N : PTm n) {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] harmonicValSum B F N (a * b) ≐
      harmonicValSum B F N a + harmonicValSum B F N b :=
  weightedValSum_mul harmonicLogWeight N (pairT B F) ha hb

theorem harmonicValSum_pow (B F N : PTm n) {a : PTm n} (k : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] harmonicValSum B F N (pw a k) ≐ k * harmonicValSum B F N a :=
  weightedValSum_pow harmonicLogWeight N k (pairT B F) ha

theorem harmonicValSum_power_product (B F N : PTm n) {a b m₁ m₂ : PTm n}
    (hm₁ : Γ ⊢[PRAAx] le one m₁) (hm₂ : Γ ⊢[PRAAx] le one m₂) :
    Γ ⊢[PRAAx] harmonicValSum B F N (pw m₁ a * pw m₂ b) ≐
      a * harmonicValSum B F N m₁ + b * harmonicValSum B F N m₂ :=
  (harmonicValSum_mul B F N (pw_one_le hm₁ a) (pw_one_le hm₂ b)).eqTrans
    (congrAdd (harmonicValSum_pow B F N a hm₁) (harmonicValSum_pow B F N b hm₂))

theorem harmonicValSum_mono_of_dvd (B F N : PTm n) {a b : PTm n}
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] dvd a b) :
    Γ ⊢[PRAAx] le (harmonicValSum B F N a) (harmonicValSum B F N b) :=
  weightedValSum_mono_of_dvd harmonicLogWeight N (pairT B F) ha hb hd

theorem harmonicValSum_product (B F : PTm n) (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] harmonicValSum B F N (product f x N) ≐ harmonicExponentSum B F f N x :=
  weightedValSum_product f harmonicLogWeight N x (pairT B F)

theorem harmonicValSum_lower_of_primewiseDvd (B F : PTm n) (f : PTm 2) {N x M : PTm n}
    (hM : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] primewiseDvd f N x M) :
    Γ ⊢[PRAAx] le (harmonicExponentSum B F f N x) (harmonicValSum B F N M) :=
  weightedValSum_lower_of_primewiseDvd f harmonicLogWeight hM hd

theorem harmonicValSum_stabilizes_of_below (B F : PTm n) {N N' m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hbel : Γ ⊢[PRAAx] below m N) (hle : Γ ⊢[PRAAx] le N N') :
    Γ ⊢[PRAAx] harmonicValSum B F N' m ≐ harmonicValSum B F N m :=
  weightedValSum_stabilizes_of_below harmonicLogWeight (pairT B F) hm hbel hle

theorem logNum_two_le_of_le_two {p : PTm n} (B F : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] le (logNum B F two) (logNum B F p) :=
  Order.monus_le_of_le_add (le_trans (S_mono F (mul_le_mul_left B hp)) (Common.le_add_monus _ _))

theorem logNum_two_mul_exponentSum_le (B F : PTm n) (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] le (logNum B F two * exponentSum f N x) (harmonicExponentSum B F f N x) := by
  ipra_induct N using [subst_exponentSum, subst_harmonicExponentSum, subst_logNum, PTm.subst_mul]
  · have h1 := sum_zero (Γ := Γ) (exponentBody f) x
    have h2 := sum_zero (Γ := Γ) (weightedExponentBody f harmonicLogWeight) (pairT x (pairT B F))
    exact le_congr ((congrMul (.eqRefl _) h1).eqTrans (mul_zero _)).eqSymm h2.eqSymm (le_refl zero)
  · ipra_step [ih] using [subst_exponentSum, subst_harmonicExponentSum, subst_logNum, PTm.subst_mul]
    ipra_scope j sh Δ shifting [B, F, x]
    let c := logNum B' F' two
    have hs1 := sum_succ' (Γ := Δ) (exponentBody f) j x'
    have hs2 := sum_succ' (Γ := Δ) (weightedExponentBody f harmonicLogWeight) j
      (pairT x' (pairT B' F'))
    have hlhs : Δ ⊢[PRAAx] c * exponentSum f (succ j) x' ≐
        c * exponentSum f j x' + c * inst2 (exponentBody f) j x' :=
      (congrMul (.eqRefl c) hs1).eqTrans (mul_add _ _ _)
    refine le_congr hlhs.eqSymm hs2.eqSymm (add_le_add₂ ih ?_)
    have hrt : Δ ⊢[PRAAx]
        inst2 (weightedExponentBody f harmonicLogWeight) j (pairT x' (pairT B' F')) ≐
        isP j * inst2 f j x' * logNum B' F' j :=
      (weightedExponentBody_at (Γ := Δ) f harmonicLogWeight j x' (pairT B' F')).eqTrans
        (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Δ) j B' F'))
    rw [exponentBody_at f j x']
    refine le_congr (.eqRefl _) hrt.eqSymm ?_
    ipra_cases isP_01 j as [hz, ho] with []
    · have hl : ((isP j ≐ zero) :: Δ) ⊢[PRAAx] c * (isP j * inst2 f j x') ≐ zero :=
        (congrMul (.eqRefl c) (mul_eq_zero_of_left hz)).eqTrans (mul_zero c)
      have hr : ((isP j ≐ zero) :: Δ) ⊢[PRAAx] isP j * inst2 f j x' * logNum B' F' j ≐ zero :=
        mul3_zero_left hz
      exact le_congr hl.eqSymm hr.eqSymm (le_refl zero)
    · have hp : _ ⊢[PRAAx] le two j := (prime_of_isP ho).andE₁
      have hmul := mul_le_mul_left (isP j * inst2 f j x') (logNum_two_le_of_le_two B' F' hp)
      exact le_congr (mul_comm _ _) (.eqRefl _) hmul

theorem logNum_two_mul_valSum_le (B F N m : PTm n) :
    Γ ⊢[PRAAx] le (logNum B F two * valSum N m) (harmonicValSum B F N m) := by
  have h := logNum_two_mul_exponentSum_le (Γ := Γ) B F (val (var 0) (var 1)) N m
  have heq : Γ ⊢[PRAAx]
      harmonicExponentSum B F (val (var 0) (var 1)) N m ≐ harmonicValSum B F N m := by
    apply sum_congr_bounded
    ipra_enter [_hi] using [subst_pairT]
    let Δ : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have h1 := weightedExponentBody_at (Γ := Δ) (val (var 0) (var 1)) harmonicLogWeight (var 0)
      (Syn.shift m) (pairT (Syn.shift B) (Syn.shift F))
    have hv : inst2 (val (var 0) (var 1)) (var 0) (Syn.shift m) = val (var 0) (Syn.shift m) := by
      simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hv] at h1
    have h2 := weightedValBody_at (Γ := Δ) harmonicLogWeight (var 0)
      (Syn.shift m) (pairT (Syn.shift B) (Syn.shift F))
    exact h1.eqTrans h2.eqSymm
  exact le_congr (.eqRefl _) heq h

private theorem endpoint_step_le (F B : PTm n) (i m : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 4) B) (hf : Γ ⊢[PRAAx] le (num 4 * B) F) :
    Γ ⊢[PRAAx] le (F * inst2 (exponentBody (val (var 0) (var 1))) i m)
      (num 4 * inst2 (weightedValBody harmonicLogWeight) i (pairT m (pairT B F))) := by
  have hrt : Γ ⊢[PRAAx]
      inst2 (weightedValBody harmonicLogWeight) i (pairT m (pairT B F)) ≐
      isP i * val i m * logNum B F i :=
    (weightedValBody_at (Γ := Γ) harmonicLogWeight i m (pairT B F)).eqTrans
      (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Γ) i B F))
  have he := exponentBody_at (val (var 0) (var 1)) i m
  have hv : inst2 (val (var 0) (var 1)) i m = val i m := by
    simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hv] at he
  rw [he]
  refine le_congr (.eqRefl _) (congrMul (.eqRefl (num 4)) hrt).eqSymm ?_
  ipra_cases isP_01 i as [hz, ho] with [hb, hf]
  · have hl : ((isP i ≐ zero) :: Γ) ⊢[PRAAx] F * (isP i * val i m) ≐ zero :=
      (congrMul (.eqRefl F) (mul_eq_zero_of_left hz)).eqTrans (mul_zero F)
    have hr : ((isP i ≐ zero) :: Γ) ⊢[PRAAx] num 4 * (isP i * val i m * logNum B F i) ≐ zero :=
      (congrMul (.eqRefl (num 4)) (mul3_zero_left hz)).eqTrans (mul_zero (num 4))
    exact le_congr hl.eqSymm hr.eqSymm (le_refl zero)
  · have hfl := (endpoint_floor i B F (prime_of_isP ho).andE₁ hb hf).andE₁
    have hmul := mul_le_mul_left (isP i * val i m) hfl
    exact le_congr (by ipra_ring) (by ipra_ring) hmul

theorem endpoint_valSum_le_harmonicValSum (B F N m : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 4) B) (hf : Γ ⊢[PRAAx] le (num 4 * B) F) :
    Γ ⊢[PRAAx] le (F * valSum N m) (num 4 * harmonicValSum B F N m) ⋏
      le (F * valSum N m) (B * harmonicValSum B F N m) := by
  have h4 : Γ ⊢[PRAAx] le (F * valSum N m) (num 4 * harmonicValSum B F N m) := by
    ipra_induct N using [subst_valSum, subst_harmonicValSum, PTm.subst_mul]
    · have h1 := sum_zero (Γ := Γ) (exponentBody (val (var 0) (var 1))) m
      have h2 := sum_zero (Γ := Γ) (weightedValBody harmonicLogWeight) (pairT m (pairT B F))
      exact le_congr ((congrMul (.eqRefl F) h1).eqTrans (mul_zero F)).eqSymm
        ((congrMul (.eqRefl (num 4)) h2).eqTrans (mul_zero _)).eqSymm (le_refl zero)
    · ipra_step [ih] with [hb, hf] using [subst_valSum, subst_harmonicValSum, PTm.subst_mul]
      ipra_scope j sh Δ shifting [B, F, m]
      have hs1 := sum_succ' (Γ := Δ) (exponentBody (val (var 0) (var 1))) j m'
      have hs2 := sum_succ' (Γ := Δ) (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F'))
      have hlhs : Δ ⊢[PRAAx] F' * valSum (succ j) m' ≐
          F' * valSum j m' + F' * inst2 (exponentBody (val (var 0) (var 1))) j m' :=
        (congrMul (.eqRefl F') hs1).eqTrans (mul_add _ _ _)
      have hrhs : Δ ⊢[PRAAx] num 4 * harmonicValSum B' F' (succ j) m' ≐
          num 4 * harmonicValSum B' F' j m' +
          num 4 * inst2 (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F')) :=
        (congrMul (.eqRefl (num 4)) hs2).eqTrans (mul_add _ _ _)
      exact le_congr hlhs.eqSymm hrhs.eqSymm (add_le_add₂ ih (endpoint_step_le F' B' j m' hb hf))
  exact .andI h4 (le_trans h4 (mul_le_mul_right _ hb))

-- ============================================================================
-- Section 3: Two-sided `under` & binary-exponent bounds at horizon `L ≥ B * N`
-- ============================================================================

private theorem recip_factor (i B L e : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * succ i) L) :
    Γ ⊢[PRAAx] under one (pw i (isP i * e)) (fact L)
      (- ZT.ofNat (isP i * e * logNum B (fact L) i)) := by
  have hF := factorial_positive (Γ := Γ) L
  ipra_cases isP_01 i as [hz, ho] with [hB, hL, hF]
  · refine under_congr hF (.eqRefl one) (f_zero hz).eqSymm (.eqRefl _) ?_ (under_one _ hF)
    apply ZT.derive
    have heq : (isP i ≐ zero) :: Γ ⊢[PRAAx] isP i * e * logNum B (fact L) i ≐ zero :=
      mul3_zero_left hz
    simp only [ZT.toZ_neg, ZT.toZ_ofNat, natEq heq, Q.mk_zero, map_zero, neg_zero]
  · have hrate := under_reciprocal_harmonic (le_trans Common.one_le_two (prime_of_isP ho).andE₁) hB hL
    refine under_congr hF (pw_base_one _) (.eqRefl _) (.eqRefl _) ?_ (power (isP i * e) hF hrate)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, logNum, S, Q.mk_mul, map_mul]
    ring

private theorem pos_factor (i B L e : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * succ i) L) :
    Γ ⊢[PRAAx] under (pw i (isP i * e)) one (B * fact L)
      (ZT.ofNat (B * (isP i * e * logNum B (fact L) i) + fact L * (isP i * e))) := by
  have hD := Common.one_le_mul _ _ hB (factorial_positive (Γ := Γ) L)
  ipra_cases isP_01 i as [hz, ho] with [hB, hL, hD]
  · refine under_congr hD (f_zero hz).eqSymm (.eqRefl one) (.eqRefl _) ?_ (under_one _ hD)
    have heq : ((isP i ≐ zero) :: Γ) ⊢[PRAAx]
        B * (isP i * e * logNum B (fact L) i) + fact L * (isP i * e) ≐ zero :=
      (congrAdd
        ((congrMul (.eqRefl B) (mul3_zero_left hz)).eqTrans (mul_zero B))
        ((congrMul (.eqRefl (fact L)) (mul_eq_zero_of_left hz)).eqTrans (mul_zero (fact L)))).eqTrans
        (add_zero zero)
    apply ZT.derive
    rw [ZT.toZ_ofNat, ZT.toZ_ofNat, natEq heq]
  · have hrate := under_nat_harmonic (le_trans Common.one_le_two (prime_of_isP ho).andE₁) hB hL
    refine under_congr hD (.eqRefl _) (pw_base_one _) (.eqRefl _) ?_ (power (isP i * e) hD hrate)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, harmonicUpper, logNum, S]
    ipra_simps
    ring

theorem under_reciprocal_R {B L N m : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L) :
    Γ ⊢[PRAAx] under one (R N m) (fact L) (- ZT.ofNat (harmonicValSum B (fact L) N m)) := by
  let r : ZB := ⟨zero, weightedValBody harmonicLogWeight⟩
  have hF := factorial_positive (Γ := Γ) L
  have hprod := under_product_sum one fB r m m (pairT m (pairT B (fact L))) N (fact L) hF (by
    ipra_enter [hi] with [hB, hL] using [fact, subst_pairT]
    have h1 : ∀ p y : PTm (n + 1), inst2 (one : PTm 2) p y = one := fun _ _ => by simp [inst2, one]
    rw [h1, inst2_fB]
    have hrow := recip_factor (var 0) (Syn.shift B) (Syn.shift L) (val (var 0) (Syn.shift m))
      hB (le_trans (mul_le_mul_left _ hi) hL)
    refine under_congr (factorial_positive _) (.eqRefl one) (.eqRefl _) (.eqRefl _) ?_ hrow
    let Δ' : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hw : Δ' ⊢[PRAAx]
        inst2 (weightedValBody harmonicLogWeight) (var 0)
          (pairT (Syn.shift m) (pairT (Syn.shift B) (fact (Syn.shift L)))) ≐
        isP (var 0) * val (var 0) (Syn.shift m) * logNum (Syn.shift B) (fact (Syn.shift L)) (var 0) :=
      (weightedValBody_at (Γ := Δ') harmonicLogWeight (var 0) (Syn.shift m)
        (pairT (Syn.shift B) (fact (Syn.shift L)))).eqTrans
        (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Δ') (var 0) (Syn.shift B) (fact (Syn.shift L))))
    apply ZT.derive
    rw [ZT.toZ_neg, ZT.toZ_ofNat]
    simp only [r, ZB.val, inst2_zero_eq, ZT.toZ, Q.mk_zero, map_zero, zero_sub]
    have hpt : pairT (Syn.subst (fun i => var i.succ) m)
        (pairT (Syn.subst (fun i => var i.succ) B) (ap2 factF (Syn.subst (fun i => var i.succ) L) zero)) =
        pairT (Syn.shift m) (pairT (Syn.shift B) (fact (Syn.shift L))) := by
      simp only [Syn.shift, fact]
    rw [hpt]
    exact congrArg Neg.neg (natEq hw).symm)
  refine under_congr hF (prod_one N m) (.eqRefl _) (.eqRefl _) ?_ hprod
  have hz := sum_zero_body (Γ := Γ) N (pairT m (pairT B (fact L)))
  apply ZT.derive
  rw [ZT.toZ_neg, ZT.toZ_ofNat]
  simp only [r, ZB.sum, ZT.toZ, harmonicValSum, weightedValSum, natEq hz, Q.mk_zero, map_zero, zero_sub]

theorem under_reciprocal_of_pos {B L N m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L) :
    Γ ⊢[PRAAx] under one m (fact L) (- ZT.ofNat (harmonicValSum B (fact L) N m)) := by
  have hpos := Common.pos_of_one_le hm
  have hdiv : Γ ⊢[PRAAx] le (R N m) m := dvd_le' (R_pos N m) (inv_all hpos).andE₁ hpos
  exact under_mono (.andI (le_refl one) hm) (under_reciprocal_R hB hL)
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm hdiv)

private def harmonicUpperValBody : PTm 2 :=
  fstT (sndT (var 1)) * weightedValBody harmonicLogWeight +
  sndT (sndT (var 1)) * exponentBody (val (var 0) (fstT (var 1)))

private theorem pbody_eval_eq (B F i m : PTm n) :
    Γ ⊢[PRAAx]
      inst2 harmonicUpperValBody i (pairT m (pairT B F)) ≐
      B * (isP i * val i m * logNum B F i) + F * (isP i * val i m) := by
  have hB_eq : Γ ⊢[PRAAx] fstT (sndT (pairT m (pairT B F))) ≐ B :=
    (congrFst (snd_pair m (pairT B F))).eqTrans (fst_pair B F)
  have hF_eq : Γ ⊢[PRAAx] sndT (sndT (pairT m (pairT B F))) ≐ F :=
    (congrSnd (snd_pair m (pairT B F))).eqTrans (snd_pair B F)
  have hw : Γ ⊢[PRAAx]
      inst2 (weightedValBody harmonicLogWeight) i (pairT m (pairT B F)) ≐
      isP i * val i m * logNum B F i :=
    (weightedValBody_at (Γ := Γ) harmonicLogWeight i m (pairT B F)).eqTrans
      (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Γ) i B F))
  have hv_raw : inst2 (exponentBody (val (var 0) (fstT (var 1)))) i (pairT m (pairT B F)) =
      isP i * val i (fstT (pairT m (pairT B F))) := by
    have h1 : Syn.subst ![i, pairT m (pairT B F)] (isP (var 0)) = isP i := by
      simpa only [Syn.subst_var, Matrix.cons_val_zero] using
        FactorVector.subst_isP ![i, pairT m (pairT B F)] (var 0)
    have h2 : Syn.subst ![i, pairT m (pairT B F)] (val (var 0) (fstT (var 1))) =
        val i (fstT (pairT m (pairT B F))) := by
      simp only [subst_val, subst_fstT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
    change Syn.subst ![i, pairT m (pairT B F)] (isP (var 0) * val (var 0) (fstT (var 1))) = _
    rw [PTm.subst_mul, h1, h2]
  have hv : Γ ⊢[PRAAx]
      inst2 (exponentBody (val (var 0) (fstT (var 1)))) i (pairT m (pairT B F)) ≐
      isP i * val i m := by
    rw [hv_raw]
    exact congrMul (.eqRefl _) (ValuationMul.val_congr i (fst_pair m (pairT B F)))
  have hpb : inst2 harmonicUpperValBody i (pairT m (pairT B F)) =
      fstT (sndT (pairT m (pairT B F))) *
        inst2 (weightedValBody harmonicLogWeight) i (pairT m (pairT B F)) +
      sndT (sndT (pairT m (pairT B F))) *
        inst2 (exponentBody (val (var 0) (fstT (var 1)))) i (pairT m (pairT B F)) := by
    simp only [harmonicUpperValBody, inst2, PTm.subst_add, PTm.subst_mul,
      subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hpb]
  exact congrAdd (congrMul hB_eq hw) (congrMul hF_eq hv)

private theorem sum_pbody_eq (B F N m : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF harmonicUpperValBody) N (pairT m (pairT B F)) ≐
      B * harmonicValSum B F N m + F * valSum N m := by
  ipra_induct N using [subst_harmonicValSum, subst_valSum, PTm.subst_add, PTm.subst_mul, subst_pairT]
  · have h1 := sum_zero (Γ := Γ) harmonicUpperValBody (pairT m (pairT B F))
    have h2 := sum_zero (Γ := Γ) (weightedValBody harmonicLogWeight) (pairT m (pairT B F))
    have h3 := sum_zero (Γ := Γ) (exponentBody (val (var 0) (var 1))) m
    exact h1.eqTrans ((congrAdd ((congrMul (.eqRefl B) h2).eqTrans (mul_zero B))
      ((congrMul (.eqRefl F) h3).eqTrans (mul_zero F))).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih] using [subst_harmonicValSum, subst_valSum, PTm.subst_add, PTm.subst_mul, subst_pairT]
    ipra_scope j sh Δ shifting [B, F, m]
    have hs1 := sum_succ' (Γ := Δ) harmonicUpperValBody j (pairT m' (pairT B' F'))
    have hs2 := sum_succ' (Γ := Δ) (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F'))
    have hs3 := sum_succ' (Γ := Δ) (exponentBody (val (var 0) (var 1))) j m'
    have hterm : Δ ⊢[PRAAx] inst2 harmonicUpperValBody j (pairT m' (pairT B' F')) ≐
        B' * inst2 (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F')) +
        F' * inst2 (exponentBody (val (var 0) (var 1))) j m' := by
      have hw : Δ ⊢[PRAAx]
          inst2 (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F')) ≐
          isP j * val j m' * logNum B' F' j :=
        (weightedValBody_at (Γ := Δ) harmonicLogWeight j m' (pairT B' F')).eqTrans
          (congrMul (.eqRefl _) (harmonicLogWeight_at (Γ := Δ) j B' F'))
      have he := exponentBody_at (val (var 0) (var 1)) j m'
      have hv : inst2 (val (var 0) (var 1)) j m' = val j m' := by
        simp only [inst2, subst_val, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hv] at he
      rw [he]
      exact (pbody_eval_eq (Γ := Δ) B' F' j m').eqTrans
        (congrAdd (congrMul (.eqRefl B') hw.eqSymm) (.eqRefl _))
    have hrearr : Δ ⊢[PRAAx]
        (B' * harmonicValSum B' F' j m' + F' * valSum j m') +
        (B' * inst2 (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F')) +
         F' * inst2 (exponentBody (val (var 0) (var 1))) j m') ≐
        B' * (harmonicValSum B' F' j m' +
              inst2 (weightedValBody harmonicLogWeight) j (pairT m' (pairT B' F'))) +
        F' * (valSum j m' + inst2 (exponentBody (val (var 0) (var 1))) j m') := by
      ipra_ring
    exact hs1.eqTrans ((congrAdd ih hterm).eqTrans
      (hrearr.eqTrans (congrAdd (congrMul (.eqRefl B') hs2.eqSymm)
        (congrMul (.eqRefl F') hs3.eqSymm))))

theorem under_R_harmonic {B L N m : PTm n}
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L) :
    Γ ⊢[PRAAx] under (R N m) one (B * fact L)
      (ZT.ofNat (B * harmonicValSum B (fact L) N m + fact L * valSum N m)) := by
  let r : ZB := ⟨harmonicUpperValBody, zero⟩
  have hD := Common.one_le_mul _ _ hB (factorial_positive (Γ := Γ) L)
  have hprod := under_product_sum fB one r m m (pairT m (pairT B (fact L))) N (B * fact L) hD (by
    ipra_enter [hi] with [hB, hL] using [fact, subst_pairT]
    have h1 : ∀ p y : PTm (n + 1), inst2 (one : PTm 2) p y = one := fun _ _ => by simp [inst2, one]
    rw [h1, inst2_fB]
    have hrow := pos_factor (var 0) (Syn.shift B) (Syn.shift L) (val (var 0) (Syn.shift m))
      hB (le_trans (mul_le_mul_left _ hi) hL)
    refine under_congr (Common.one_le_mul _ _ hB (factorial_positive _))
      (.eqRefl _) (.eqRefl one) (.eqRefl _) ?_ hrow
    let Δ' : List (Fm PTm (n + 1)) := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hpb := pbody_eval_eq (Γ := Δ') (Syn.shift B) (fact (Syn.shift L)) (var 0) (Syn.shift m)
    apply ZT.derive
    rw [ZT.toZ_ofNat]
    simp only [r, ZB.val, inst2_zero_eq, ZT.toZ, Q.mk_zero, map_zero, sub_zero]
    have hpt : pairT (Syn.subst (fun i => var i.succ) m)
        (pairT (Syn.subst (fun i => var i.succ) B) (ap2 factF (Syn.subst (fun i => var i.succ) L) zero)) =
        pairT (Syn.shift m) (pairT (Syn.shift B) (fact (Syn.shift L))) := by
      simp only [Syn.shift, fact]
    rw [hpt]
    exact (natEq hpb).symm)
  have hz := sum_zero_body (Γ := Γ) N (pairT m (pairT B (fact L)))
  have hsum := sum_pbody_eq (Γ := Γ) B (fact L) N m
  refine under_congr hD (.eqRefl _) (prod_one N m) (.eqRefl _) ?_ hprod
  apply ZT.derive
  rw [ZT.toZ_ofNat]
  simp only [r, ZB.sum, ZT.toZ, natEq hz, natEq hsum, Q.mk_zero, map_zero, sub_zero]

theorem under_smooth_of_below {B L N m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hbel : Γ ⊢[PRAAx] below m N)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L) :
    Γ ⊢[PRAAx] under m one (B * fact L)
      (ZT.ofNat (B * harmonicValSum B (fact L) N m + fact L * valSum N m)) :=
  under_congr (Common.one_le_mul _ _ hB (factorial_positive L))
    (reconstruct_of_below hm hbel) (.eqRefl one) (.eqRefl _) (ZT.derive rfl)
    (under_R_harmonic hB hL)

theorem under_smooth_absorbed_of_below {B L N m : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hbel : Γ ⊢[PRAAx] below m N)
    (hB : Γ ⊢[PRAAx] le (num 4) B) (hF : Γ ⊢[PRAAx] le (num 4 * B) (fact L))
    (hL : Γ ⊢[PRAAx] le (B * N) L) :
    Γ ⊢[PRAAx] under m one (B * fact L)
      (ZT.ofNat ((B + num 4) * harmonicValSum B (fact L) N m)) := by
  have hB1 : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 3)) hB
  have hD := Common.one_le_mul _ _ hB1 (factorial_positive (Γ := Γ) L)
  have hu := under_smooth_of_below hm hbel hB1 hL
  have habs := (endpoint_valSum_le_harmonicValSum B (fact L) N m hB hF).andE₁
  refine under_weaken hD hu ?_
  ipra_zle sl habs

theorem harmonicValSum_le_of_le_two_pow {B L N m K : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (hub : Γ ⊢[PRAAx] le m (pw two K))
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L)
    (h3 : Γ ⊢[PRAAx] le (B * num 3) L) :
    Γ ⊢[PRAAx] le (B * harmonicValSum B (fact L) N m) (K * harmonicUpper two B L) := by
  have hF := factorial_positive (Γ := Γ) L
  have hD := Common.one_le_mul _ _ hB hF
  have hrec := change_scale (b := - ZT.ofNat (B * harmonicValSum B (fact L) N m))
    hF hD (under_reciprocal_of_pos hm hB hL) (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat]
      ipra_simps
      ring)
  have htwo := power K hD (under_nat_harmonic Common.one_le_two hB h3)
  have htwo' := under_congr hD (.eqRefl (pw two K)) (pw_base_one K) (.eqRefl _) (ZT.derive rfl) htwo
  have hcmp := under_compare hD htwo' hrec
    (le_congr (Common.mul_one_right m).eqSymm (Common.mul_one_right (pw two K)).eqSymm hub)
  have hmul : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat K * ZT.ofNat (harmonicUpper two B L))
      (ZT.ofNat (K * harmonicUpper two B L)) := by
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
  exact le_of_zle_neg_ofNat (IntOrder.zle_congr rfl (ZT.toZ_eq hmul) hcmp)

theorem harmonicValSum_lower_of_two_pow_le_R {B L N m K : PTm n}
    (hlb : Γ ⊢[PRAAx] le (pw two K) (R N m))
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le (B * N) L)
    (h3 : Γ ⊢[PRAAx] le (B * num 3) L) :
    Γ ⊢[PRAAx] le (K * (B * logNum B (fact L) two))
      (B * harmonicValSum B (fact L) N m + fact L * valSum N m) := by
  have hF := factorial_positive (Γ := Γ) L
  have hD := Common.one_le_mul _ _ hB hF
  have hup := under_R_harmonic (m := m) hB hL
  have htwo := power K hF (under_reciprocal_harmonic Common.one_le_two hB h3)
  have htwo' := change_scale (b := - ZT.ofNat (K * (B * logNum B (fact L) two)))
    hF hD htwo (by
      apply ZT.derive
      simp only [ZT.toZ_mul, ZT.toZ_neg, ZT.toZ_ofNat, logNum, S]
      ipra_simps
      ring)
  have htwo'' := under_congr hD (pw_base_one K) (.eqRefl (pw two K)) (.eqRefl _) (ZT.derive rfl) htwo'
  have hcmp := under_compare hD hup htwo''
    (le_congr (Common.mul_one_right (pw two K)).eqSymm (Common.mul_one_right (R N m)).eqSymm hlb)
  exact le_of_zle_neg_ofNat hcmp

#print axioms subst_harmonicValSum
#print axioms subst_harmonicExponentSum
#print axioms subst_valSum
#print axioms harmonicLogWeight_at
#print axioms column_val_sum_eq
#print axioms column_linear_val_sum_eq
#print axioms harmonicValSum_congr_arg
#print axioms harmonicValSum_one
#print axioms harmonicValSum_mul
#print axioms harmonicValSum_pow
#print axioms harmonicValSum_power_product
#print axioms harmonicValSum_mono_of_dvd
#print axioms harmonicValSum_product
#print axioms harmonicValSum_lower_of_primewiseDvd
#print axioms harmonicValSum_stabilizes_of_below
#print axioms logNum_two_le_of_le_two
#print axioms logNum_two_mul_exponentSum_le
#print axioms logNum_two_mul_valSum_le
#print axioms endpoint_valSum_le_harmonicValSum
#print axioms under_reciprocal_R
#print axioms under_reciprocal_of_pos
#print axioms under_R_harmonic
#print axioms under_smooth_of_below
#print axioms under_smooth_absorbed_of_below
#print axioms harmonicValSum_le_of_le_two_pow
#print axioms harmonicValSum_lower_of_two_pow_le_R

end LeanProofs.IPRA.Analysis.HarmonicWeightedValuationBounds
