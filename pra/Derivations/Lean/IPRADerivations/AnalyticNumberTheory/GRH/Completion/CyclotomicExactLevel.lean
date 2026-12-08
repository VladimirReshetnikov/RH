import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicExactDivides
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramCyclotomicLevel

/-!
# The final level at the computed `Φ_(q₁)`, from exactness of the cyclotomic divisions

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x = φ(q₁)`.
`CyclotomicProgramCyclotomicLevel.selected_level_at_cyclotomic_program` gives the final level at
the discriminant of the computed `Φ_(q₁)` under two hypotheses beyond the public guards:
`degree : cyclotomicDegree q₁ = φ(q₁)` and
`divides : zeroRemainder (monicList (cyclotomicRow q₁) φ(q₁)) φ(q₁) (q₁ − 1)`.

This module discharges both:

* `degree` unconditionally (`CyclotomicExactDegree.cyclotomic_degree_phi`, for `q₁ ≥ 1`; here
  `q₁ ≥ 1` because `φ(q₁) = f ≥ 1` and `φ(0) = 0`);
* `divides` from `cyclotomicExact q₁` (`CyclotomicExactDivides`): every division
  `(X^m − 1)/∏_{d ∣ m, d < m} Φ_d` with `1 ≤ m ≤ q₁` computed by the table is exact (only
  `m = q₁` is used).

Main theorems:

* `exact_at_of_degree_zero`: exactness holds trivially where `deg P_m = 0` (that is, `m = 1`);
* `exact_at_of_factor`: exactness at `m` follows from any factorization `X^m − 1 = M_m·C` at every
  point (so `exactAt` says exactly that `P_m` divides `X^m − 1`);
* `divides_at_phi`: for a term `q` with `1 ≤ φ(q)` and `cyclotomicExact q`, the computed
  `Φ_q` has degree `φ(q)` and divides `X^q − 1`;
* `selected_level_at_exact_cyclotomic`: the conclusion of `selected_level_at_cyclotomic_program`
  with the single extra hypothesis `hExact : cyclotomicExact q₁`.

Hypotheses that remain in `selected_level_at_exact_cyclotomic`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index): `hExact : cyclotomicExact q₁`, the exactness of the cyclotomic divisions up to
`q₁`. It is not proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactLevel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (zeroRemainder)
open CyclotomicRowsConstantBridge (monicList)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree)
open CyclotomicProgramCyclotomicLevel (selected_level_at_cyclotomic_program)
open CyclotomicExactDegree (cyclotomic_degree_phi cyclotomic_degree_congr phi_congr phi_zero)
open CyclotomicExactDivides (cyclotomicExact exactAt divisorDegree divisorMonic exact_at_of cyclotomic_divides)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul evaluate)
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

/-! ### What exactness at one `m` amounts to -/

/-- **Exactness at `m = 1`** (and wherever the divisor product is constant): the division by a
monic polynomial of degree zero leaves the empty remainder. -/
theorem exact_at_of_degree_zero {n : ℕ} {Θ : List (Fm PTm n)} (k : PTm n)
    (hD0 : Θ ⊢[PRAAx] divisorDegree k ≐ zero) : Θ ⊢[PRAAx] exactAt k := by
  refine CyclotomicExactRemainder.sequence_ext _ _ (divisorDegree k) _ _ _ _
    (Analysis.GaussianRationalMonicReduction.remainder_succ _ _ _ (succ k)) (.eqRefl _) ?_
  ipra_enter [hi] with [hD0]
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) hD0 hi)

/-- **Exactness is the existence of a cofactor.** If `X^(k+1) − 1 = M_(k+1)·C` at every point for
some list `C` of length `c+1`, and `deg P_(k+1) ≥ 1`, then `exactAt k`. -/
theorem exact_at_of_factor {n : ℕ} {Θ : List (Fm PTm n)} (k C c : PTm n)
    (hD : Θ ⊢[PRAAx] le one (divisorDegree k)) (hC : Θ ⊢[PRAAx] length C ≐ succ c)
    (factor : Θ ⊢[PRAAx] .all (evaluate (LeanProofs.IPRA.Analysis.GaussianRationalPowerMinusOne.polynomial (succ (Syn.shift k))) (var 0) ≐
      qmul (evaluate (Syn.shift (divisorMonic k)) (var 0)) (evaluate (Syn.shift C) (var 0)))) :
    Θ ⊢[PRAAx] exactAt k :=
  CyclotomicExactRemainder.zero_remainder_of_factor _ C _ c k hD (monic_list_length _ _)
    (monic_list_lead _ _) hC factor

/-! ### Degree and divisibility at a term `q` with `φ(q) ≥ 1` -/

/-- `φ(q) ≥ 1` forces `q ≥ 1`. -/
theorem one_le_of_phi {n : ℕ} {Θ : List (Fm PTm n)} (q : PTm n) (hf : Θ ⊢[PRAAx] le one (phi q)) :
    Θ ⊢[PRAAx] le one q := by
  refine .orE (zero_or_succ q) ?_ ?_
  · have p0 : (q ≐ zero) :: Θ ⊢[PRAAx] phi q ≐ zero := (phi_congr Prf.hyp0).eqTrans phi_zero
    exact lt_zero_absurd _ (lt_congr (.eqRefl _) p0 hf.wk)
  · exact lt_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)

/-- **Degree and divisibility of the computed `Φ_q`.** For `φ(q) ≥ 1` and exactness up to `q`:
`deg Φ_q = φ(q)` and the monic polynomial of the rows of `Φ_q` divides `X^q − 1`. -/
theorem divides_at_phi {n : ℕ} {Θ : List (Fm PTm n)} (q : PTm n) (hf : Θ ⊢[PRAAx] le one (phi q))
    (hExact : Θ ⊢[PRAAx] cyclotomicExact q) :
    Θ ⊢[PRAAx] (cyclotomicDegree q ≐ phi q) ⋏
      zeroRemainder (monicList (cyclotomicRow q) (phi q)) (phi q) (pred q) := by
  have hq1 := one_le_of_phi q hf
  have hq : Θ ⊢[PRAAx] q ≐ succ (pred q) := Common.pos_of_one_le hq1
  have degree : Θ ⊢[PRAAx] cyclotomicDegree q ≐ phi q := cyclotomic_degree_phi q hq1
  have degreeSucc : Θ ⊢[PRAAx] cyclotomicDegree (succ (pred q)) ≐ phi q :=
    (cyclotomic_degree_congr hq.eqSymm).eqTrans degree
  have he : Θ ⊢[PRAAx] le one (cyclotomicDegree (succ (pred q))) :=
    le_congr (.eqRefl _) degreeSucc.eqSymm hf
  have below : Θ ⊢[PRAAx] lt (pred q) q := le_congr (.eqRefl _) hq.eqSymm (le_refl _)
  have atSucc := cyclotomic_divides (pred q) (exact_at_of q (pred q) hExact below) he
  have moved := Prf.eqSubst (Ax := PRAAx) (Γ := Θ)
    (zeroRemainder (monicList (cyclotomicRow (var 0)) (var 1)) (var 1) (var 2) : Fm PTm 3)
    ![succ (pred q), cyclotomicDegree (succ (pred q)), pred q] ![q, phi q, pred q]
    (fun i => by fin_cases i; exact hq.eqSymm; exact degreeSucc; exact .eqRefl _)
    (by simpa using atSucc)
  exact .andI degree (by simpa using moved)

/-! ### The final level -/

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of the computed `Φ_(q₁)`, from exactness.** -/
theorem selected_level_at_exact_cyclotomic (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hExact : Γ ⊢[PRAAx] cyclotomicExact (conductor s.leftModulus x))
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
  have both := divides_at_phi (conductor s.leftModulus x) hf hExact
  exact selected_level_at_cyclotomic_program s x t j srcF srcG large orig twistDivides both.andE₁
    both.andE₂ later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactLevel
