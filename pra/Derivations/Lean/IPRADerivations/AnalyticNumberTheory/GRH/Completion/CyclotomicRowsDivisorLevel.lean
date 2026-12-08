import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsFinalLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsEulerRows

/-!
# The final level at the discriminant of a monic integer divisor of `X^(q₁) − 1`

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x`. `F` is a
list of `f` rational rows of length one, standing for the monic polynomial
`Φ = Y^f + F_0·Y^(f−1) + … + F_(f−1)`, and `monicList F f` is its Gaussian coefficient list. `C` is a
list of `q₁+2` rational rows of length one (`C_0·Y^(q₁+1) + … + C_(q₁+1)`).

This module removes the rows `G`, `H` from `CyclotomicRowsFinalLevel`: they are computed from `F`
and `C` by the rational programs of the tree (`CyclotomicRowsEulerRows`):
`G = differentRows F f` (`X·Φ'` reduced modulo `F`), `H = cofactorRows F C f (q₁−1)` (`C` reduced
modulo `F`). Their shapes, their integrality and their coefficient matches are derived.

Main theorems:

* `discriminant_of_integer_divisor`: for arbitrary terms, `D = discriminant F (differentRows F f) d f`
  satisfies `1 ≤ D ≤ (q·d)^(2f)` and `N(differentRows F f) ∣ q^f`;
* `selected_level_at_integer_divisor`: the conclusion of `selected_level_at_pi_bracket` at
  `D = discriminant F (differentRows F f) d f`.

Hypotheses that remain in `selected_level_at_integer_divisor`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index):

* `len`, `fRows`, `iF`: `F` is a list of `f` integer rows of length one (`Φ` is a monic integer
  polynomial of degree `f`);
* `divides`: `Φ` divides `X^(q₁) − 1` (`zeroRemainder (monicList F f) f (q₁ − 1)`: the Gaussian
  monic division of `X^(q₁) − 1` by `Φ` leaves remainder zero);
* `cLen`, `cRows`, `iC`, `cMatch`: `C` is a list of `q₁+2` integer rows of length one whose
  coefficients are those of the computed cofactor
  `GaussianPowerFactorMonicQuotient.cofactor (monicList F f) f (q₁ − 1)` (the quotient
  `(X^(q₁) − 1)/Φ`, padded with leading zeros to `q₁+2` coefficients): the integer cofactor.

Not proved: that such `F` and `C` exist for the term `q₁`, and that `Φ` is the `q₁`-th cyclotomic
polynomial. Any monic integer divisor of `X^(q₁) − 1` of degree `f` with integer cofactor satisfies
the hypotheses, so `D` is identified with `|d_L|` only when `Φ = Φ_(q₁)`; the tree has no program
for the cyclotomic polynomial of a term.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsDivisorLevel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (zeroRemainder cofactor)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows)
open CyclotomicRowsConstantBridge (monicList rowList sameEntries)
open CyclotomicRowsEulerRows (differentRows cofactorRows different_shape cofactor_shape
  different_integer cofactor_integer different_match cofactor_match)
open CyclotomicRowsFinalLevel (discriminant_of_cyclotomic_rows selected_level_at_cyclotomic_rows)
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

/-- **The discriminant bounds of a monic integer divisor of `X^q − 1` with integer cofactor.** -/
theorem discriminant_of_integer_divisor {n : ℕ} {Θ : List (Fm PTm n)} (F C q d f : PTm n)
    (hf : Θ ⊢[PRAAx] le one f) (hq : Θ ⊢[PRAAx] le one q) (hd : Θ ⊢[PRAAx] le one d)
    (len : Θ ⊢[PRAAx] length F ≐ f) (fRows : Θ ⊢[PRAAx] rowShape F f zero)
    (iF : Θ ⊢[PRAAx] integerRows F f zero)
    (divides : Θ ⊢[PRAAx] zeroRemainder (monicList F f) f (pred q))
    (cLen : Θ ⊢[PRAAx] length C ≐ succ (succ (succ (pred q))))
    (cRows : Θ ⊢[PRAAx] rowShape C (succ (succ (succ (pred q)))) zero)
    (iC : Θ ⊢[PRAAx] integerRows C (succ (succ (succ (pred q)))) zero)
    (cMatch : Θ ⊢[PRAAx] sameEntries (rowList C (succ (succ (succ (pred q)))))
      (cofactor (monicList F f) f (pred q)) (succ (succ (succ (pred q))))) :
    let D := discriminant F (differentRows F f) d f
    Θ ⊢[PRAAx] le one D ⋏ le D (pw (q*d) (levelPower f)) ⋏
      dvd (normMagnitude F (differentRows F f) f) (pw q f) :=
  discriminant_of_cyclotomic_rows F (differentRows F f) (cofactorRows F C f (pred q)) q d f hf hq hd
    len fRows (different_shape F f) (cofactor_shape F C f (pred q)) iF
    (different_integer F f hf len fRows iF)
    (cofactor_integer F C f (pred q) hf len fRows cLen cRows iF iC) divides
    (different_match F f hf len fRows) (cofactor_match F C f (pred q) hf len fRows cLen cRows cMatch)

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of a monic integer divisor of `X^(q₁) − 1`.** The rows
`G`, `H` of `selected_level_at_cofactor_remainder` are computed from `F` and from the integer
cofactor `C`. -/
theorem selected_level_at_integer_divisor (s : Inputs) (x t F C j : PTm 1)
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
    (cLen : Γ ⊢[PRAAx] length C ≐ succ (succ (succ (pred (conductor s.leftModulus x)))))
    (cRows : Γ ⊢[PRAAx] rowShape C (succ (succ (succ (pred (conductor s.leftModulus x))))) zero)
    (iC : Γ ⊢[PRAAx] integerRows C (succ (succ (succ (pred (conductor s.leftModulus x))))) zero)
    (cMatch : Γ ⊢[PRAAx] sameEntries (rowList C (succ (succ (succ (pred (conductor s.leftModulus x))))))
      (cofactor (monicList F (fullCount s.leftModulus x)) (fullCount s.leftModulus x)
        (pred (conductor s.leftModulus x)))
      (succ (succ (succ (pred (conductor s.leftModulus x))))))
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
  exact selected_level_at_cyclotomic_rows s x t F (differentRows F f) (cofactorRows F C f k) j
    srcF srcG large orig twistDivides len fRows (different_shape F f) (cofactor_shape F C f k) iF
    (different_integer F f hf len fRows iF) (cofactor_integer F C f k hf len fRows cLen cRows iF iC)
    divides (different_match F f hf len fRows)
    (cofactor_match F C f k hf len fRows cLen cRows cMatch) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsDivisorLevel
