import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramDivisorLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramTable

/-!
# The final level at the discriminant of the computed `Φ_(q₁)`

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x = φ(q₁)`.
`cyclotomicRow q₁` is the row form of the coefficient list of `Φ_(q₁)` computed by the standard
recursion `Φ_n = (X^n − 1)/∏_{d ∣ n, d < n} Φ_d` (`CyclotomicProgramTable`); its rows are integers
of length one, `cyclotomicDegree q₁` of them, for every term `q₁`.

Main theorems:

* `discriminant_of_cyclotomic_program`: for arbitrary terms, the discriminant bounds
  `1 ≤ D ≤ (q·d)^(2f)` and `N(differentRows Φ f) ∣ q^f` at `Φ = cyclotomicRow q`;
* `selected_level_at_cyclotomic_program`: the conclusion of `selected_level_at_pi_bracket` at
  `D = discriminant (cyclotomicRow q₁) (differentRows (cyclotomicRow q₁) f) d f`.

Hypotheses that remain in `selected_level_at_cyclotomic_program`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index):

* `degree : cyclotomicDegree q₁ = φ(q₁)`: the computed `Φ_(q₁)` has degree `φ(q₁)`;
* `divides : zeroRemainder (monicList (cyclotomicRow q₁) φ(q₁)) φ(q₁) (q₁ − 1)`: the monic
  polynomial `X^(φ(q₁)) + Σ_r Φ_(q₁)[r+1]·X^(φ(q₁)−1−r)` divides `X^(q₁) − 1`.

Both are consequences of one fact about the recursion that is not proved: every division
`(X^n − 1)/∏_{d ∣ n, d < n} Φ_d` with `n ≤ q₁` is exact (then the product of the `Φ_d` over all
divisors is `X^n − 1`, the leading kept digit is one, and the degree identity follows from
`Σ_{d ∣ n} φ(d) = n`, `SumPhi.sum_phi_at`). Integrality, row shapes and the cofactor are proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramCyclotomicLevel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (zeroRemainder)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows subst_integerRows)
open CyclotomicRowsConstantBridge (monicList)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicProgramDivisorLevel (discriminant_of_monic_divisor selected_level_at_monic_divisor)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree cyclotomic_row_length
  cyclotomic_row_shape cyclotomic_row_integer)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant normMagnitude)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)

/-! ### The computed rows at a given degree -/

theorem integer_rows_count {n : ℕ} {Θ : List (Fm PTm n)} {F m m' c : PTm n}
    (hm : Θ ⊢[PRAAx] m ≐ m') (h : Θ ⊢[PRAAx] integerRows F m c) :
    Θ ⊢[PRAAx] integerRows F m' c := by
  have out := Prf.eqSubst (Ax := PRAAx) (Γ := Θ) (integerRows (var 0) (var 1) (var 2) : Fm PTm 3)
    ![F,m,c] ![F,m',c] (fun i => by fin_cases i; exact .eqRefl _; exact hm; exact .eqRefl _)
    (by simpa using h)
  simpa using out

/-- The rows of the computed `Φ_q`, read at a degree `f` equal to the computed degree. -/
theorem cyclotomic_rows_at {n : ℕ} {Θ : List (Fm PTm n)} (q f : PTm n)
    (degree : Θ ⊢[PRAAx] cyclotomicDegree q ≐ f) :
    Θ ⊢[PRAAx] length (cyclotomicRow q) ≐ f ⋏ rowShape (cyclotomicRow q) f zero ⋏
      integerRows (cyclotomicRow q) f zero :=
  .andI ((cyclotomic_row_length q).eqTrans degree)
    (.andI (LeanProofs.IPRA.Analysis.RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr
      (.eqRefl _) degree (.eqRefl _) (cyclotomic_row_shape q)) (integer_rows_count degree (cyclotomic_row_integer q)))

/-! ### The discriminant and the final level -/

/-- **The discriminant bounds at the computed `Φ_q`.** -/
theorem discriminant_of_cyclotomic_program {n : ℕ} {Θ : List (Fm PTm n)} (q d f : PTm n)
    (hf : Θ ⊢[PRAAx] le one f) (hq : Θ ⊢[PRAAx] le one q) (hd : Θ ⊢[PRAAx] le one d)
    (degree : Θ ⊢[PRAAx] cyclotomicDegree q ≐ f)
    (divides : Θ ⊢[PRAAx] zeroRemainder (monicList (cyclotomicRow q) f) f (pred q)) :
    let Φ := cyclotomicRow q
    let D := discriminant Φ (differentRows Φ f) d f
    Θ ⊢[PRAAx] le one D ⋏ le D (pw (q*d) (levelPower f)) ⋏
      dvd (normMagnitude Φ (differentRows Φ f) f) (pw q f) := by
  have rows := cyclotomic_rows_at q f degree
  exact discriminant_of_monic_divisor (cyclotomicRow q) q d f hf hq hd rows.andE₁ rows.andE₂.andE₁
    rows.andE₂.andE₂ divides

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of the computed `Φ_(q₁)`.** -/
theorem selected_level_at_cyclotomic_program (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (degree : Γ ⊢[PRAAx] cyclotomicDegree (conductor s.leftModulus x) ≐ fullCount s.leftModulus x)
    (divides : Γ ⊢[PRAAx] zeroRemainder
      (monicList (cyclotomicRow (conductor s.leftModulus x)) (fullCount s.leftModulus x))
      (fullCount s.leftModulus x) (pred (conductor s.leftModulus x)))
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
  have rows := cyclotomic_rows_at (conductor s.leftModulus x) (fullCount s.leftModulus x) degree
  exact selected_level_at_monic_divisor s x t (cyclotomicRow (conductor s.leftModulus x)) j srcF srcG
    large orig twistDivides rows.andE₁ rows.andE₂.andE₁ rows.andE₂.andE₂ divides later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramCyclotomicLevel
