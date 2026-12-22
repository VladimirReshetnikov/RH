import IPRADerivations.Foundations.StandardModel.StandardNumeralEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedCharacterReading
import IPRADerivations.AnalyticNumberTheory.DirichletCharacters.RootWeightReading
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.TwistedEvaluatorOne

/-!
# The standard value of the compiled twisted evaluator at one

The actual principal-twist table has the rounded series reading at every
cutoff and precision. A cofinal sequence of observations converges to the
named Dirichlet L-function. The error `M / 2^K` in the finite iPRA margin
tends to zero along this sequence. With `B = ⌊d/2⌋ · φ(Q)`, the resulting
lower bound is `3/(8(B+1))`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedTableReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue term_subst naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_num)
open StandardArithmetic
open LeanProofs.IPRA.Foundations.StandardArithmeticFunctions (eval_half_par eval_phi)
open TwistedCharacterReading
open scoped BigOperators
open Filter

variable {k : Nat}

private theorem eval_weight (K n : PTm k) (e : Fin k → Nat) :
    termValue (rootWeight K one one n) e =
      RootWeightReading.weight (termValue K e) 1 1 (termValue n e) := by
  have raw : Syn.subst ![K,one,one,n] (rootWeight (var 0 : PTm 4) (var 1) (var 2) (var 3)) =
      rootWeight K one one n := by
    rw [subst_rootWeight]
    rfl
  rw [← raw, term_subst, RootWeightReading.weight]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem eval_series (C : PTm 2) (N K d Q : PTm k) (e : Fin k → Nat)
    (hd : Nat.Prime (termValue d e)) (ho : termValue d e % 2 = 1) (hQ : 0 < termValue Q e)
    (hc : Nat.Coprime (termValue Q e) (termValue d e))
    (support : ∀ {j : Nat} {Γ : List (Fm PTm j)} {p q : PTm j},
      (Γ ⊢[PRAAx] Primes.prime p) → (Γ ⊢[PRAAx] le one q) →
        (Γ ⊢[PRAAx] charCarriesUnits C (p*q) (quadTwistPar p q))) :
    termValue (ap2 (sumF (tabSerB rwG C)) N (pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q)))) e =
      ∑ j ∈ Finset.range (termValue N e),
        coefficient C (termValue d e) (termValue Q e) ((j+1) % (termValue d e * termValue Q e)) *
          RootWeightReading.weight (termValue K e) 1 1 (j+1) := by
  rw [eval_sumF]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let e' : Fin (k+1) → Nat := Fin.cases j e
  let d' := Syn.shift d
  let Q' := Syn.shift Q
  let K' := Syn.shift K
  let i : PTm (k+1) := var 0
  have shD : termValue d' e' = termValue d e := eval_shift d e j
  have shQ : termValue Q' e' = termValue Q e := eval_shift Q e j
  have shK : termValue K' e' = termValue K e := eval_shift K e j
  have sem := context_sound d' Q' e' (by rw [shD]; exact hd) (by rw [shD]; exact ho)
    (by rw [shQ]; exact hQ) (by rw [shD, shQ]; exact hc)
  have hq := rcc_one_le_mod (rcc_prime_one_le (primeProof d' Q')) (secondPositive d' Q') (.eqRefl (d'*Q'))
  have r := naturalTerms_sound (real_one_table_series_at C hq (support (primeProof d' Q') (secondPositive d' Q')) i K') e' sem
  change termValue (inst2 (tabSerB rwG C) i (pairT (d'*Q') (pairT (oneWeightParam K') (quadTwistPar d' Q')))) e' =
    termValue (inst2 (perB C) (succ i) (pairT (d'*Q') (quadTwistPar d' Q')) * rootWeight K' one one (succ i)) e' at r
  have read := StandardArithmetic.eval_eq e' (perB_at C (succ i) (d'*Q') (quadTwistPar d' Q'))
  have pos : 0 < termValue (d'*Q') e' := by rw [eval_mul, shD, shQ]; exact Nat.mul_pos hd.pos hQ
  rw [eval_mul, read, eval_coefficient, eval_rem _ _ _ pos, eval_weight, eval_mul, shD, shQ, shK, eval_succ, eval_var] at r
  have sh1 : Syn.shift (one : PTm k) = one := by simp [Syn.shift]
  have shiftZ : Syn.shift (pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q))) =
      pairT (d'*Q') (pairT (oneWeightParam K') (quadTwistPar d' Q')) := by
    simp only [d', Q', K', shift_pairT, oneWeightParam, rcc_shift_mul, sh1]
  rwa [← shiftZ, eval_inst2, eval_var, eval_shift] at r

/-- Read the divided difference of the two actual evaluator parts. -/
noncomputable def readTable (N d Q K : PTm k) (e : Fin k → Nat) : ℂ :=
  let U := twistedOneTable N d Q K
  ((termValue U.pos e : ℂ) - termValue U.neg e) / (2 : ℂ)^(termValue K e)

/-- At every cutoff and precision, the standard value of the compiled
principal-twist evaluator is the rounded prefix of its named character. -/
theorem readTable_eq_roundedPrefix (N K d Q : PTm k) (e : Fin k → Nat)
    (hd : Nat.Prime (termValue d e)) (ho : termValue d e % 2 = 1) (hQ : 0 < termValue Q e)
    (hc : Nat.Coprime (termValue Q e) (termValue d e)) :
    readTable N d Q K e =
      RootWeightReading.roundedPrefix (fun n => character (termValue d e) (termValue Q e) hd ho hQ hc n)
        (termValue N e) (termValue K e) 1 1 := by
  let U := twistedOneTable N d Q K
  let z := pairT (d*Q) (pairT (oneWeightParam K) (quadTwistPar d Q))
  have h := twisted_one_table_parts N K (primeProof d Q) (secondPositive d Q)
  have hq := rcc_one_le_mod (rcc_prime_one_le (primeProof d Q)) (secondPositive d Q) (.eqRefl (d*Q))
  have f := tab_eval rwG quadTwistP quadTwistM (N := N) (y := oneWeightParam K) (t := quadTwistPar d Q) hq
  have he := context_sound d Q e hd ho hQ hc
  have readP : termValue U.pos e = termValue (ap2 (sumF (tabSerB rwG quadTwistP)) N z) e :=
    naturalTerms_sound (h.andE₁.eqTrans f.andE₁) e he
  have readM : termValue U.neg e = termValue (ap2 (sumF (tabSerB rwG quadTwistM)) N z) e :=
    naturalTerms_sound (h.andE₂.eqTrans f.andE₂) e he
  change ((termValue U.pos e : ℂ) - termValue U.neg e) / (2 : ℂ)^(termValue K e) = _
  rw [readP, readM, eval_series quadTwistP N K d Q e hd ho hQ hc twist_unit_factorP,
    eval_series quadTwistM N K d Q e hd ho hQ hc twist_unit_factorM]
  simp only [RootWeightReading.roundedPrefix, Nat.cast_sum, Nat.cast_mul,
    character_natCast, residueValue, Complex.ofReal_sub, Complex.ofReal_natCast]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun _ _ => ?_)
  push_cast
  ring

/-- The standard value of a call to the compiled signed table. -/
noncomputable def tableValue (N d Q K : Nat) : ℂ :=
  readTable (var 0 : PTm 4) (var 1) (var 2) (var 3) ![N,d,Q,K]

theorem tableValue_eq_roundedPrefix {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (N K : Nat) :
    tableValue N d Q K =
      RootWeightReading.roundedPrefix (fun n => character d Q hd ho hQ hc n) N K 1 1 :=
  readTable_eq_roundedPrefix (var 0 : PTm 4) (var 3) (var 1) (var 2) ![N,d,Q,K] hd ho hQ hc

/-- A cofinal sequence of literal evaluator calls at exponent one. -/
noncomputable def standardSample (s d Q : Nat) : ℂ := tableValue (2^s) d Q (s+s)

/-- At one the cofinal observations converge to the Mathlib L-function
of the actual twisted quadratic character. -/
theorem standardSample_tendsto_LFunction {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    Tendsto (fun s => standardSample s d Q) atTop (nhds ((character d Q hd ho hQ hc).LFunction 1)) := by
  let : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
  let χ := character d Q hd ho hQ hc
  have ordered := OrderedDirichletSeries.tendsto_LFunction χ 1 (character_period_sum hd ho hQ hc)
    (fun x => χ.norm_le_one x) (s := 1) (by simp)
  have h := RootWeightReading.roundedPrefix_tendsto_of_ordered (χ ·) 1 1 (by decide)
    (fun n => χ.norm_le_one n) (by simpa using ordered)
  refine h.congr (fun s => ?_)
  simpa only [standardSample, Nat.one_mul, χ] using (tableValue_eq_roundedPrefix hd ho hQ hc (2^s) (s+s)).symm

private theorem finite_margin (d Q A M K : PTm k) :
    let V := twistedOneTable M d Q K
    context d Q ⊢[PRAAx] le (succ (half d * Totient.phi Q)) A ⟶ le (num 4 * (A * A)) M ⟶
      le (num 3 * pw two K + num 8 * A * V.neg) (num 8 * A * V.pos + num 8 * A * M) := by
  refine .impI (.impI ?_)
  exact twisted_one_table_margin_with_rounding_of_count (N := M) K (primeProof d Q).wk.wk
    (oddProof d Q).wk.wk (secondPositive d Q).wk.wk (coprimeProof d Q).wk.wk Prf.hyp1 Prf.hyp0

/-- At every precision and cutoff `M ≥ 4L²`, the rounding allowance `M/2^K`
suffices for the reciprocal bound with parameter `L`. -/
theorem tableValue_re_lower_with_rounding_of_count {d Q L : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (hL : d / 2 * Q.totient < L) (M K : Nat) (hM : 4 * (L*L) ≤ M) :
    (3 : ℝ) / (8 * (L : ℝ)) ≤ (tableValue M d Q K).re + (M : ℝ) / (2 : ℝ)^K := by
  let N : PTm 4 := var 0
  let D : PTm 4 := var 1
  let P : PTm 4 := var 2
  let J : PTm 4 := var 3
  let A : PTm 4 := num L
  let e : Fin 4 → Nat := ![M,d,Q,K]
  let V := twistedOneTable N D P J
  have ha : naturalTerms.Holds (le (succ (half D * Totient.phi P)) A) e := by
    apply (holds_le _ _ e).2
    simp only [A, eval_num, eval_succ, eval_mul, (eval_half_par D e).1, eval_phi P e]
    exact hL
  have hn : naturalTerms.Holds (le (num 4 * (A*A)) N) e := by
    apply (holds_le _ _ e).2
    simp only [A, eval_mul, eval_num]
    exact hM
  have sem := context_sound D P e hd ho hQ hc
  have he := (holds_le _ _ e).1 ((naturalTerms_sound (finite_margin D P A N J) e sem) ha hn)
  change termValue (num 3 * pw two J + num 8 * A * V.neg) e ≤
    termValue (num 8 * A * V.pos + num 8 * A * N) e at he
  simp only [A, eval_add, eval_mul, eval_num, eval_pw, eval_two] at he
  change 3 * 2^K + 8 * L * termValue V.neg e ≤
    8 * L * termValue V.pos e + 8 * L * M at he
  have hr : (3 : ℝ) * (2 : ℝ)^K + 8 * (L : ℝ) * (termValue V.neg e : ℝ) ≤
      8 * (L : ℝ) * (termValue V.pos e : ℝ) + 8 * (L : ℝ) * M := by
    exact_mod_cast he
  have hRe : (tableValue M d Q K).re =
      ((termValue V.pos e : ℝ) - termValue V.neg e) / (2 : ℝ)^K := by
    have v : tableValue M d Q K =
        (((termValue V.pos e : ℝ) - termValue V.neg e) / (2 : ℝ)^K : ℝ) := by
      push_cast
      rfl
    exact congrArg Complex.re v
  have hL' : 0 < (L : ℝ) := Nat.cast_pos.mpr (_root_.lt_of_le_of_lt (Nat.zero_le _) hL)
  rw [hRe, ← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hr]

private theorem count_lt_modulus {d Q : Nat} (hd : Nat.Prime d) (hQ : 0 < Q) :
    d / 2 * Q.totient < d * Q :=
  _root_.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.totient_le Q))
    (Nat.mul_lt_mul_of_pos_right (Nat.div_lt_self hd.pos (show 1 < (2 : Nat) by decide)) hQ)

/-- The rounding estimate with `L = dQ`. -/
theorem tableValue_re_lower_with_rounding {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (M K : Nat) (hM : 4 * ((d*Q)*(d*Q)) ≤ M) :
    (3 : ℝ) / (8 * (d : ℝ) * Q) ≤ (tableValue M d Q K).re + (M : ℝ) / (2 : ℝ)^K := by
  simpa only [Nat.cast_mul, _root_.mul_assoc] using
    tableValue_re_lower_with_rounding_of_count hd ho hQ hc (count_lt_modulus hd hQ) M K hM

/-- The samples `M = 2^s` and `K = 2s` have vanishing rounding error.
The entire reciprocal margin survives in the limit. -/
theorem LFunction_one_re_lower_of_count {d Q L : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) (hL : d / 2 * Q.totient < L) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    (3 : ℝ) / (8 * (L : ℝ)) ≤ ((character d Q hd ho hQ hc).LFunction 1).re := by
  let : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
  have samples : Tendsto (fun s => (standardSample s d Q).re) atTop
      (nhds ((character d Q hd ho hQ hc).LFunction 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (standardSample_tendsto_LFunction hd ho hQ hc)
  have err : Tendsto (fun s : Nat => (1 : ℝ) / (2 : ℝ)^s) atTop (nhds 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num)
  have limit := samples.add err
  rw [_root_.add_zero] at limit
  apply ge_of_tendsto limit
  filter_upwards [eventually_ge_atTop (4 * (L*L))] with s hs
  have h := tableValue_re_lower_with_rounding_of_count hd ho hQ hc hL (2^s) (s+s)
    (hs.trans Nat.lt_two_pow_self.le)
  have cost : ((2^s : Nat) : ℝ) / (2 : ℝ)^(s+s) = (1 : ℝ) / (2 : ℝ)^s := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    field_simp
  rw [cost] at h
  exact h

/-- The smallest admissible parameter is one more than the count of either sign. -/
theorem LFunction_one_re_lower_exact {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    (3 : ℝ) / (8 * ((d / 2 * Q.totient + 1 : Nat) : ℝ)) ≤ ((character d Q hd ho hQ hc).LFunction 1).re :=
  LFunction_one_re_lower_of_count hd ho hQ hc (Nat.lt_succ_self _)

/-- The weaker estimate using the full modulus as denominator parameter. -/
theorem LFunction_one_re_lower_reciprocal {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    (3 : ℝ) / (8 * (d : ℝ) * Q) ≤ ((character d Q hd ho hQ hc).LFunction 1).re := by
  simpa only [Nat.cast_mul, _root_.mul_assoc] using
    LFunction_one_re_lower_of_count hd ho hQ hc (count_lt_modulus hd hQ)

/-- The original lower bound at one. -/
theorem LFunction_one_re_lower {d Q : Nat} (hd : Nat.Prime d) (ho : d % 2 = 1)
    (hQ : 0 < Q) (hc : Nat.Coprime Q d) :
    letI : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
    (19 : ℝ) / (64 * (d : ℝ) * Q) ≤ ((character d Q hd ho hQ hc).LFunction 1).re := by
  let : NeZero (d*Q) := ⟨(Nat.mul_pos hd.pos hQ).ne'⟩
  have h : (19 : ℝ) / (64 * (d : ℝ) * Q) ≤ 3 / (8 * (d : ℝ) * Q) := by
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0 ≤ (d : ℝ) * Q by positivity]
  exact h.trans (LFunction_one_re_lower_reciprocal hd ho hQ hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistedTableReading
