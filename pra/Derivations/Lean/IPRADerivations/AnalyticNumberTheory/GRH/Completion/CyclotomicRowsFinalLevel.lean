import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelDiscriminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsConstantBridge

/-!
# The final level at the discriminant of monic integer rows dividing `X^n − 1`

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x`. `F` is a
list of `f` rational rows of length one, standing for the monic polynomial
`Φ = Y^f + F_0·Y^(f−1) + … + F_(f−1)`; `monicList F f` is the Gaussian coefficient list of `Φ`.
`G`, `H` are lists of `f` rows standing for polynomials of degree `< f`.

`SelectedLevelDiscriminant.selected_level_at_cofactor_remainder` selects the final prime at the
discriminant term `D = discriminant F G d f = d^f·|N(G)|²` from the row data of
`FinalLevelDifferentNorm.discriminant_of_cofactor_remainder`, among them two hypotheses on
computed objects: `gInt`, `hInt` (the multiplication matrices of `G` and `H` modulo `F` are integer
matrices) and `constant` (the rational product remainder of `G·H` modulo `F` is the constant `q₁`).
This module derives all three from statements about the rows:

* `gInt`, `hInt` from the integrality of the rows of `F`, `G`, `H`
  (`CyclotomicRowsIntegerCompanion.multiplication_matrix_integer`);
* `constant` from: `Φ` divides `X^(q₁) − 1` (`divides : zeroRemainder (monicList F f) f (q₁ − 1)`), and the
  rows `G`, `H` carry the coefficients of `X·Φ'` and of the cofactor `(X^(q₁) − 1)/Φ`, each reduced
  modulo `Φ` (`CyclotomicRowsConstantBridge.constant_of_cyclotomic_rows`).

Main theorems:

* `discriminant_of_cyclotomic_rows`: for arbitrary terms, `1 ≤ D`, `D ≤ (q·d)^(2f)` and
  `N(G) ∣ q^f` for `D = discriminant F G d f`, from the row hypotheses with `Φ ∣ X^q − 1`;
* `selected_level_at_cyclotomic_rows`: the conclusion of `selected_level_at_pi_bracket` at
  `D = discriminant F G d f`.

Hypotheses that remain in `selected_level_at_cyclotomic_rows`, besides the public guards of
`selected_level_at_pi_bracket` (`source` twice, `18480 ∣ q`, `q ∣ 2·(d+1)`, the cutoff floor and
the grid index):

* `len`, `fRows`, `gRows`, `hRows`: `F` has `f` rows, all three row lists have `f` rows of length
  one;
* `iF`, `iG`, `iH`: the rows of `F`, `G`, `H` are integers;
* `divides`: `Φ` divides `X^(q₁) − 1`;
* `gMatch`, `hMatch`: the coefficients of `G` and `H` are those of `X·Φ'` and of the cofactor,
  reduced modulo `Φ`.

Not proved: the existence of such rows for the term `q₁`. The tree has no program for the
cyclotomic polynomial of a term, so `F` is still an arbitrary monic integer divisor of
`X^(q₁) − 1`, and nothing identifies `D` with `|d_L|` (that needs `Φ` irreducible of degree
`φ(q₁) = f`). Any monic integer divisor of `X^(q₁) − 1` of degree `f` (for instance `X^f − 1`
when `f ∣ q₁`), with the matching rows `G`, `H`, satisfies the hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsFinalLevel

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open LeanProofs.IPRA.Analysis.GaussianPowerFactorMonicQuotient (zeroRemainder)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicRowsIntegerCompanion (integerRows multiplication_matrix_integer)
open CyclotomicRowsConstantBridge (monicList rowList derivativeRemainder cofactorRemainder sameEntries
  constant_of_cyclotomic_rows)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant discriminant_of_cofactor_remainder normMagnitude)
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
open SelectedLevelDiscriminant (selected_level_at_cofactor_remainder conductor_twist_positive)

/-- **The discriminant bounds of integer rows whose monic polynomial divides `X^q − 1`.** For
arbitrary terms: `D = discriminant F G d f` satisfies `1 ≤ D ≤ (q·d)^(2f)` and `N(G) ∣ q^f`. -/
theorem discriminant_of_cyclotomic_rows {n : ℕ} {Θ : List (Fm PTm n)} (F G H q d f : PTm n)
    (hf : Θ ⊢[PRAAx] le one f) (hq : Θ ⊢[PRAAx] le one q) (hd : Θ ⊢[PRAAx] le one d)
    (len : Θ ⊢[PRAAx] length F ≐ f)
    (fRows : Θ ⊢[PRAAx] rowShape F f zero) (gRows : Θ ⊢[PRAAx] rowShape G f zero)
    (hRows : Θ ⊢[PRAAx] rowShape H f zero)
    (iF : Θ ⊢[PRAAx] integerRows F f zero) (iG : Θ ⊢[PRAAx] integerRows G f zero)
    (iH : Θ ⊢[PRAAx] integerRows H f zero)
    (divides : Θ ⊢[PRAAx] zeroRemainder (monicList F f) f (pred q))
    (gMatch : Θ ⊢[PRAAx] sameEntries (rowList G f) (derivativeRemainder F f) f)
    (hMatch : Θ ⊢[PRAAx] sameEntries (rowList H f) (cofactorRemainder F f (pred q)) f) :
    let C := discriminant F G d f
    Θ ⊢[PRAAx] le one C ⋏ le C (pw (q*d) (levelPower f)) ⋏ dvd (normMagnitude F G f) (pw q f) :=
  discriminant_of_cofactor_remainder F G H q d f hf len hq hd fRows gRows hRows
    (multiplication_matrix_integer F G f hf fRows gRows iF iG)
    (multiplication_matrix_integer F H f hf fRows hRows iF iH)
    (constant_of_cyclotomic_rows F G H f (pred q) q hf len fRows (Common.pos_of_one_le hq).eqSymm divides
      gMatch hMatch)

variable {Γ : List (Fm PTm 1)}

/-- **The final level at the discriminant of monic integer rows dividing `X^(q₁) − 1`.** The
conclusion of `selected_level_at_pi_bracket` at `D = d^f·|N(G)|²`, with the hypotheses of
`selected_level_at_cofactor_remainder` on computed matrices and remainders replaced by statements
about the rows. -/
theorem selected_level_at_cyclotomic_rows (s : Inputs) (x t F G H j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (len : Γ ⊢[PRAAx] length F ≐ fullCount s.leftModulus x)
    (fRows : Γ ⊢[PRAAx] rowShape F (fullCount s.leftModulus x) zero)
    (gRows : Γ ⊢[PRAAx] rowShape G (fullCount s.leftModulus x) zero)
    (hRows : Γ ⊢[PRAAx] rowShape H (fullCount s.leftModulus x) zero)
    (iF : Γ ⊢[PRAAx] integerRows F (fullCount s.leftModulus x) zero)
    (iG : Γ ⊢[PRAAx] integerRows G (fullCount s.leftModulus x) zero)
    (iH : Γ ⊢[PRAAx] integerRows H (fullCount s.leftModulus x) zero)
    (divides : Γ ⊢[PRAAx] zeroRemainder (monicList F (fullCount s.leftModulus x))
      (fullCount s.leftModulus x) (pred (conductor s.leftModulus x)))
    (gMatch : Γ ⊢[PRAAx] sameEntries (rowList G (fullCount s.leftModulus x))
      (derivativeRemainder F (fullCount s.leftModulus x)) (fullCount s.leftModulus x))
    (hMatch : Γ ⊢[PRAAx] sameEntries (rowList H (fullCount s.leftModulus x))
      (cofactorRemainder F (fullCount s.leftModulus x) (pred (conductor s.leftModulus x)))
      (fullCount s.leftModulus x))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let D := discriminant F G s.twist (fullCount s.leftModulus x)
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
  have positive := conductor_twist_positive s x t srcF srcG principal
  have hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x) :=
    (cofinal_weight_guards s x t one srcF srcG principal orig).andE₂.andE₁
  exact selected_level_at_cofactor_remainder s x t F G H j srcF srcG large orig twistDivides len
    fRows gRows hRows
    (multiplication_matrix_integer F G _ hf fRows gRows iF iG)
    (multiplication_matrix_integer F H _ hf fRows hRows iF iH)
    (constant_of_cyclotomic_rows F G H _ _ _ hf len fRows
      (Common.pos_of_one_le positive.andE₁).eqSymm divides gMatch hMatch)
    later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsFinalLevel
