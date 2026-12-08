import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsDivisorLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramCofactor

/-!
# The final level at a monic integer divisor of `X^(q₁) − 1`, with the computed cofactor

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x`. `F` is a
list of `f` rational rows of length one, standing for the monic polynomial
`Φ = Y^f + F_0·Y^(f−1) + … + F_(f−1)`, and `monicList F f` is its Gaussian coefficient list.

`CyclotomicRowsDivisorLevel.selected_level_at_integer_divisor` asks for rows `C` of the integer
cofactor `(X^(q₁) − 1)/Φ` (`cLen`, `cRows`, `iC`, `cMatch`). This module supplies them:
`C = CyclotomicProgramCofactor.cofactorProgram F f (q₁ − 1)`, the quotient digits of the rational
Horner division of `X^(q₁) − 1` by `F`, with its length, shape, integrality and coefficient match.

Main theorems:

* `discriminant_of_monic_divisor`: for arbitrary terms, `D = discriminant F (differentRows F f) d f`
  satisfies `1 ≤ D ≤ (q·d)^(2f)` and `N(differentRows F f) ∣ q^f`;
* `selected_level_at_monic_divisor`: the conclusion of `selected_level_at_pi_bracket` at
  `D = discriminant F (differentRows F f) d f`.

Hypotheses that remain in `selected_level_at_monic_divisor`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index):

* `len`, `fRows`, `iF`: `F` is a list of `f` integer rows of length one (`Φ` is a monic integer
  polynomial of degree `f`);
* `divides`: `Φ` divides `X^(q₁) − 1` (`zeroRemainder (monicList F f) f (q₁ − 1)`).

Not proved: that such `F` exists for the term `q₁`, and that `Φ` is the `q₁`-th cyclotomic
polynomial (see `CyclotomicProgramCyclotomicLevel` for the program of `Φ_(q₁)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramDivisorLevel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (zeroRemainder)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsConstantBridge (monicList)
open CyclotomicRowsEulerRows (differentRows)
open CyclotomicRowsDivisorLevel (discriminant_of_integer_divisor selected_level_at_integer_divisor)
open CyclotomicProgramCofactor (cofactorProgram program_length program_shape program_integer
  program_match)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant normMagnitude)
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

/-- **The discriminant bounds of a monic integer divisor of `X^q − 1`.** The integer cofactor is
computed. -/
theorem discriminant_of_monic_divisor {n : ℕ} {Θ : List (Fm PTm n)} (F q d f : PTm n)
    (hf : Θ ⊢[PRAAx] le one f) (hq : Θ ⊢[PRAAx] le one q) (hd : Θ ⊢[PRAAx] le one d)
    (len : Θ ⊢[PRAAx] length F ≐ f) (fRows : Θ ⊢[PRAAx] rowShape F f zero)
    (iF : Θ ⊢[PRAAx] integerRows F f zero)
    (divides : Θ ⊢[PRAAx] zeroRemainder (monicList F f) f (pred q)) :
    let D := discriminant F (differentRows F f) d f
    Θ ⊢[PRAAx] le one D ⋏ le D (pw (q*d) (levelPower f)) ⋏
      dvd (normMagnitude F (differentRows F f) f) (pw q f) :=
  discriminant_of_integer_divisor F (cofactorProgram F f (pred q)) q d f hf hq hd len fRows iF divides
    (program_length _ _ _) (program_shape _ _ _) (program_integer _ _ _ hf fRows iF)
    (program_match _ _ _ hf len fRows)

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of a monic integer divisor of `X^(q₁) − 1`.** As
`selected_level_at_integer_divisor`, without the cofactor rows. -/
theorem selected_level_at_monic_divisor (s : Inputs) (x t F j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (len : Γ ⊢[PRAAx] length F ≐ fullCount s.leftModulus x)
    (fRows : Γ ⊢[PRAAx] rowShape F (fullCount s.leftModulus x) zero)
    (iF : Γ ⊢[PRAAx] integerRows F (fullCount s.leftModulus x) zero)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F (fullCount s.leftModulus x))
      (fullCount s.leftModulus x) (pred (conductor s.leftModulus x)))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let D := discriminant F (differentRows F (fullCount s.leftModulus x)) s.twist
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
  let f := fullCount s.leftModulus x
  let k := pred (conductor s.leftModulus x)
  exact selected_level_at_integer_divisor s x t F (cofactorProgram F f k) j srcF srcG large orig
    twistDivides len fRows iF divides (program_length _ _ _) (program_shape _ _ _)
    (program_integer _ _ _ hf fRows iF) (program_match _ _ _ hf len fRows) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramDivisorLevel
