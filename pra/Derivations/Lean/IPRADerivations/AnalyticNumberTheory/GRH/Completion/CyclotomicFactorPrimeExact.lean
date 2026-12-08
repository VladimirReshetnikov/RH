import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicFactorPrimeDivisor
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianCyclicGeometricPolynomial

/-!
# Exactness of the cyclotomic division at a prime, and the final level at a prime conductor

Notation as in `CyclotomicExactDivides`: `exactAt k` says that the monic division of `X^(k+1) − 1`
by `P_(k+1) = ∏_{d ∣ k+1, d < k+1} Φ_d` leaves remainder zero. `Primes.prime p` is
`2 ≤ p ∧ ∀ e, 2 ≤ e < p → e ∤ p`. `G_m = 1 + X + … + X^(m−1)` is the list of `m` ones
(`GaussianCyclicGeometricPolynomial.coefficients m`).

Proved, for arbitrary terms:

* `monomial_value`: the Gaussian list `1, 0, …, 0` of length `m+1` has the value `z^m` at every
  point `z`; hence `binomial_value`: `(X^m − 1)(z) = z^m − 1`, and `linear_value`:
  `(X − 1)(z) = z − 1`;
* `prime_factor`: if `P_(k+1) = 1·Φ_1`, then `X^(k+1) − 1 = M_(k+1)·G_(k+1)` at every point
  (`M_(k+1)` the monic list of `P_(k+1)`, with the values of `X − 1`);
* `exact_at_prime`: **for a prime `p`, `exactAt (p − 1)`**: the division of `X^p − 1` by `P_p` is
  exact;
* `divides_at_exact`: the degree and divisibility statement of
  `CyclotomicExactLevel.divides_at_phi` from exactness at `q` alone (`exactAt (q − 1)`) instead
  of exactness at every `m ≤ q`;
* `selected_level_at_exact_conductor`: the final level of
  `CyclotomicExactLevel.selected_level_at_exact_cyclotomic` with `hExact : cyclotomicExact q₁`
  weakened to `hAt : exactAt (q₁ − 1)`;
* `selected_level_at_prime_conductor`: the same final level when `q₁` is prime (no exactness
  hypothesis).

Hypotheses that remain in `selected_level_at_prime_conductor`, besides the public guards of
`selected_level_at_pi_bracket`: `hPrime : prime q₁`. Under the guard `18480 ∣ q` the conductor
`q₁ = q·3·J·2^s` is never prime, so this case is not the one the final level uses. What remains
open for the general conductor is `exactAt (q₁ − 1)` for composite `q₁`, i.e. that
`∏_{d ∣ q₁, d < q₁} Φ_d` divides `X^(q₁) − 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicFactorPrimeExact

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero qadd qmul evaluate horner hornerF horner_zero horner_succ)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (power power_zero power_succ)
open GaussianCyclicGeometricPolynomial (coefficients coefficients_length geometric_factorization)
open GaussianPowerFactorMonicQuotient (zeroRemainder)
open CyclotomicRowsConstantBridge (monicList)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree)
open CyclotomicProgramCyclotomicLevel (selected_level_at_cyclotomic_program)
open CyclotomicExactDegree (cyclotomic_degree_phi cyclotomic_degree_congr)
open CyclotomicExactDivides (exactAt divisorList divisorMonic cyclotomic_divides)
open CyclotomicExactLevel (exact_at_of_factor one_le_of_phi)
open CyclotomicFactorPrimeDivisor (noDivisor primeDivisor no_divisor_congr prime_divisor_list
  divisor_degree prime_monic_value subst_primeDivisor)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "monomial" => GaussianRationalPowerMinusOne.monomial

section Values

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Values of `X^m` and `X^m − 1` -/

/-- The prefix law of the Horner evaluation of `1, 0, …, 0`. -/
def monomialLaw (m z j : PTm n) : Fm PTm n :=
  le j m ⟶ horner (monomial m) z (succ j) ≐ power z j

ipra_subst monomialLaw

theorem monomial_law_zero (m z : PTm n) : Γ ⊢[PRAAx] monomialLaw m z zero := by
  have lead : Γ ⊢[PRAAx] Foundations.MasterCertificate.entry (monomial m) zero ≐ qone :=
    (GaussianRationalPowerMinusOne.coefficient_at m zero (zero_lt_succ _)).eqTrans
      (RationalArithmetic.select_zero _ _ _ Signum.sg_zero)
  have h : Γ ⊢[PRAAx] horner (monomial m) z (succ zero) ≐ power z zero :=
    (horner_succ _ _ _).eqTrans ((qadd_congr ((GaussianRationalSyntheticDivision.qmul_congr (horner_zero _ _)
      (.eqRefl _)).eqTrans (GaussianRationalSyntheticDivision.qmul_zero_left _)) lead).eqTrans
        ((GaussianRationalSyntheticDivision.qzero_add _ GaussianRationalSyntheticDivision.qone_canonical).eqTrans
          (power_zero z).eqSymm))
  exact .impI h.wk

theorem monomial_law_step (m z j : PTm n) (ih : Γ ⊢[PRAAx] monomialLaw m z j) :
    Γ ⊢[PRAAx] monomialLaw m z (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) m :: Γ
  have prev : Δ ⊢[PRAAx] horner (monomial m) z (succ j) ≐ power z j :=
    .impE ih.wk (le_trans (le_succ_self _) Prf.hyp0)
  have inside : Δ ⊢[PRAAx] lt (succ j) (succ m) := Order.lt_succ_of_le Prf.hyp0
  have low : Δ ⊢[PRAAx] Foundations.MasterCertificate.entry (monomial m) (succ j) ≐ qzero :=
    (GaussianRationalPowerMinusOne.coefficient_at m (succ j) inside).eqTrans
      (RationalArithmetic.select_one _ _ _ (Signum.sg_succ _))
  exact (horner_succ _ _ _).eqTrans ((qadd_congr (.eqRefl _) low).eqTrans
    ((GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
      ((qmul_congr prev (.eqRefl _)).eqTrans (power_succ z j).eqSymm)))

/-- **`X^m` at a point**: the list `1, 0, …, 0` of length `m+1` has the value `z^m`. -/
theorem monomial_value (m z : PTm n) : Γ ⊢[PRAAx] evaluate (monomial m) z ≐ power z m := by
  have all : Γ ⊢[PRAAx] .all (monomialLaw (Syn.shift m) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_monomialLaw]
    · exact monomial_law_zero m z
    · exact monomial_law_step (Γ := monomialLaw (Syn.shift m) (Syn.shift z) (var 0) :: Γ.map Fm.shift)
        (Syn.shift m) (Syn.shift z) (var 0) Prf.hyp0
  have rule : Γ ⊢[PRAAx] monomialLaw m z m := by
    ipra_simpa_inst [subst_monomialLaw] using all.allE m
  exact (congrAp3 hornerF (GaussianRationalPowerMinusOne.monomial_length m) (.eqRefl _) (.eqRefl _)).eqTrans
    (.impE rule (le_refl _))

/-- `(X^m − 1)(z) = z^m − 1`. -/
theorem binomial_value (m z : PTm n) : Γ ⊢[PRAAx] evaluate (binomial m) z ≐ qsub (power z m) qone :=
  (GaussianRationalPowerMinusOne.polynomial_evaluation m z).eqTrans (qsub_congr (monomial_value m z) (.eqRefl _))

/-- `(X − 1)(z) = z − 1`, for an arbitrary (not necessarily reduced) code `z`. -/
theorem linear_value (z : PTm n) : Γ ⊢[PRAAx] evaluate (binomial (succ zero)) z ≐ qsub z qone :=
  (binomial_value _ z).eqTrans ((qsub_congr ((power_succ z zero).eqTrans
    ((qmul_congr (power_zero z) (.eqRefl _)).eqTrans (GaussianRationalFiniteProduct.raw_one_left z)))
      (.eqRefl _)).eqTrans (GaussianRationalSyntheticCoefficientValues.qadd_recode_left z (qnegative qone)))

/-! ### Exactness at a prime -/

/-- **The factorization at a prime.** If `P_(k+1) = 1·Φ_1`, then
`X^(k+1) − 1 = M_(k+1)·(1 + X + … + X^k)` at the point `z`. -/
theorem prime_factor (k z : PTm n) (hL : Γ ⊢[PRAAx] divisorList k ≐ primeDivisor) :
    Γ ⊢[PRAAx] evaluate (binomial (succ k)) z ≐
      qmul (evaluate (divisorMonic k) z) (evaluate (coefficients (succ k)) z) :=
  (binomial_value (succ k) z).eqTrans ((geometric_factorization (succ k) z).eqSymm.eqTrans
    (qmul_congr ((prime_monic_value k z hL).eqTrans (linear_value z)).eqSymm (.eqRefl _)))

/-- Exactness at `m = k+1` when `k ≥ 1` and no `e` with `2 ≤ e ≤ k` divides `k+1`. -/
theorem exact_at_of_no_divisor (k : PTm n) (hk : Γ ⊢[PRAAx] le (succ zero) k)
    (hnd : Γ ⊢[PRAAx] noDivisor (succ k)) : Γ ⊢[PRAAx] exactAt k := by
  have hL := prime_divisor_list k hk hnd
  refine exact_at_of_factor k (coefficients (succ k)) k
    (le_congr (.eqRefl _) (divisor_degree k hL).eqSymm (le_refl _)) (coefficients_length _) ?_
  ipra_enter with [hL] using [GaussianRationalPowerMinusOne.subst_polynomial, subst_primeDivisor,
    GaussianCyclicGeometricPolynomial.subst_coefficients]
  exact prime_factor (Syn.shift k) (var 0) hL

/-- **Exactness at a prime.** For a prime `p`, the monic division of `X^p − 1` by
`P_p = ∏_{d ∣ p, d < p} Φ_d` is exact. -/
theorem exact_at_prime (p : PTm n) (hp : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime p) :
    Γ ⊢[PRAAx] exactAt (pred p) := by
  have h2 : Γ ⊢[PRAAx] le two p := hp.andE₁
  have hp1 : Γ ⊢[PRAAx] le one p := le_trans (le_succ_self one) h2
  have pp : Γ ⊢[PRAAx] p ≐ succ (pred p) := Common.pos_of_one_le hp1
  have hk : Γ ⊢[PRAAx] le (succ zero) (pred p) :=
    (succ_monus_succ _ _).eqSymm.eqTrans (le_congr (.eqRefl _) pp h2)
  exact exact_at_of_no_divisor (pred p) hk (no_divisor_congr pp hp.andE₂)

/-! ### Degree and divisibility from exactness at `q` alone -/

/-- `CyclotomicExactLevel.divides_at_phi` with `exactAt (q − 1)` in place of
`cyclotomicExact q`. -/
theorem divides_at_exact (q : PTm n) (hf : Γ ⊢[PRAAx] le one (phi q))
    (hAt : Γ ⊢[PRAAx] exactAt (pred q)) :
    Γ ⊢[PRAAx] (cyclotomicDegree q ≐ phi q) ⋏
      zeroRemainder (monicList (cyclotomicRow q) (phi q)) (phi q) (pred q) := by
  have hq1 := one_le_of_phi q hf
  have hq : Γ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq1
  have degree : Γ ⊢[PRAAx] cyclotomicDegree q ≐ phi q := cyclotomic_degree_phi q hq1
  have degreeSucc : Γ ⊢[PRAAx] cyclotomicDegree (succ (pred q)) ≐ phi q :=
    (cyclotomic_degree_congr hq.eqSymm).eqTrans degree
  have he : Γ ⊢[PRAAx] le one (cyclotomicDegree (succ (pred q))) :=
    le_congr (.eqRefl _) degreeSucc.eqSymm hf
  have atSucc := cyclotomic_divides (pred q) hAt he
  have moved := Prf.eqSubst (Ax := PRAAx) (Γ := Γ)
    (zeroRemainder (monicList (cyclotomicRow (var 0)) (var 1)) (var 1) (var 2) : Fm PTm 3)
    ![succ (pred q), cyclotomicDegree (succ (pred q)), pred q] ![q, phi q, pred q]
    (fun i => by fin_cases i; exact hq.eqSymm; exact degreeSucc; exact .eqRefl _)
    (by simpa using atSucc)
  exact .andI degree (by simpa using moved)

end Values

/-! ### The final level -/

variable {Γ : List (Fm PTm 1)}

/-- **The final level from exactness at the conductor alone.** -/
theorem selected_level_at_exact_conductor (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hAt : Γ ⊢[PRAAx] exactAt (pred (conductor s.leftModulus x)))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let Φ := cyclotomicRow (conductor s.leftModulus x)
    let D := discriminant Φ (differentRows Φ (fullCount s.leftModulus x)) s.twist
      (fullCount s.leftModulus x)
    let k := piPrecision s x
    let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    let A := integralNumerator s x t D (FinalLevelPiBracket.piDen j)
    let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) := by
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x) :=
    (cofinal_weight_guards s x t one srcF srcG principal orig).andE₂.andE₁
  have both := divides_at_exact (conductor s.leftModulus x) hf hAt
  exact selected_level_at_cyclotomic_program s x t j srcF srcG large orig twistDivides both.andE₁
    both.andE₂ later

/-- **The final level at a prime conductor**, with no exactness hypothesis. -/
theorem selected_level_at_prime_conductor (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hPrime : Γ ⊢[PRAAx] AnalyticNumberTheory.Primes.prime (conductor s.leftModulus x))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let Φ := cyclotomicRow (conductor s.leftModulus x)
    let D := discriminant Φ (differentRows Φ (fullCount s.leftModulus x)) s.twist
      (fullCount s.leftModulus x)
    let k := piPrecision s x
    let U := integralNumerator s x t D (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    let A := integralNumerator s x t D (FinalLevelPiBracket.piDen j)
    let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) :=
  selected_level_at_exact_conductor s x t j srcF srcG large orig twistDivides
    (exact_at_prime _ hPrime) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicFactorPrimeExact
