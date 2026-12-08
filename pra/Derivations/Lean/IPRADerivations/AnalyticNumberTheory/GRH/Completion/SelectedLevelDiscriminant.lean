import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelDifferentNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelFinalPrime
import IPRADerivations.DiophantineNumberTheory.GcdList

/-!
# The discriminant term of the final principal level

Notation: `q = s.leftModulus`, `d = s.twist`, `q₁ = conductor q x`, `f = fullCount q x = φ(q₁)`,
`E = levelPower f = 2·f`, `m = nearRank x`.

`SelectedLevelFinalPrime.selected_level_at_pi_bracket` selects the final prime for a powered
target that contains a term `D`, with the two hypotheses `Dlo : 1 ≤ D` and
`Dhi : D ≤ (q₁·d)^E`. This module settles what these hypotheses constrain and discharges them at
two choices of `D`.

**How `D` enters.** `integral_numerator_discriminant_factor`: the numerator of the powered target
is its value at `D = 1` times `D^(m−1)`; the denominator does not contain `D`. So the target is
`(target at D = 1) · D^(m−1)`, and `Dlo`, `Dhi` are used only to place its `E`-th root in
`[b^m, b^(24·m)]`.

**What `D` is in the source proof.** There `D = |d_L|`, the absolute discriminant of the field
`L = ℚ(√−d, ζ_{q₁})` of degree `2·f = E`, and the level target is
`κ̄^m · (M · D^(1/E) / 2π)^(m−1) · b^(−15/2)` with the root discriminant `D^(1/E)`. The bound
`Dhi` is `D^(1/E) ≤ q₁·d`, so `E` is the right exponent. For `d` an odd prime prime to `q₁` with
`d ≡ 3 (mod 4)` (the guards `source q d`, `16 ∣ q`, `q ∣ 2·(d+1)` give `d ≡ 7 (mod 8)`),
`|d_L| = d^f · |N(Φ'(ζ))|²`, where `Φ` is the `q₁`-th cyclotomic polynomial and `N` the norm of
`ℚ(ζ_{q₁})`. This is the term `FinalLevelDifferentNorm.discriminant Φ G d f` with `G = X·Φ'`.
The source uses the actual value later: its comparison of the second moments combines the level
target with the ratio of the lattice masses, which contains `(i + 1/2)·log D^(1/E)` at each
place, and `D^(1/E)` lies there between the tenth and the twelfth power of the cutoff, so it
cannot be replaced by `1`. No theorem of the present tree consumes the selected level, so
nothing here constrains `D` beyond `Dlo`, `Dhi`.

Main theorems, each with the conclusion of `selected_level_at_pi_bracket`:

* `selected_level_at_norm_divisor`: at `D = discriminant F G d f` for arbitrary rows `F`, `G`,
  from the single hypothesis `normDivides : normMagnitude F G f ∣ q₁^f` (the absolute norm of the
  row `G` in the monic quotient by `F` divides `q₁^f`). `discriminant_bounds_of_norm_dvd` is the
  underlying derivation of `Dlo`, `Dhi`.
* `selected_level_at_cofactor_remainder`: the same from the row data of
  `FinalLevelDifferentNorm.discriminant_of_cofactor_remainder` (`norm_dvd_of_cofactor_remainder`
  gives `normDivides`). Its positivity hypotheses `1 ≤ f`, `1 ≤ q₁`, `1 ≤ d` are discharged from
  the guards.
* `selected_level_at_unit_discriminant`: at `D = 1`, with no hypothesis on `D`. This instance is
  vacuous as a statement about discriminants: `Dlo` and `Dhi` hold trivially at `1`. It is a true
  statement about the target with the root discriminant replaced by `1`, which is not the level
  of the source proof (the two targets differ by the factor `D^(m−1)`).

Hypotheses that remain:

* the public guards of `selected_level_at_pi_bracket`: the two `source` guards, `18480 ∣ q`,
  `q ∣ 2·(d+1)`, the cutoff floor `cutoffWithSupply supplyThreshold s t ≤ x`, and the grid index
  `piPrecision s x ≤ j`;
* in `selected_level_at_norm_divisor`: `normDivides`;
* in `selected_level_at_cofactor_remainder`: the length of `F`, the three row shapes, the
  integrality of the multiplication matrices of `G` and `H`, and the constant remainder `q₁` of
  `G·H` modulo `F`.

Not proved: the rows `F`, `G`, `H` are arbitrary terms. The tree has no program for the
cyclotomic polynomial of a term `q₁`, so nothing identifies `F` with `Φ`, `G` with `X·Φ'` or
`discriminant F G d f` with `|d_L|`. `normDivides` holds for every pair of rows whose norm is a
divisor of `q₁^f`, for instance a unit.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelDiscriminant

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialMonicCompanion (rowShape)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integerMatrix)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (embed scalarZero)
open LeanProofs.IPRA.Analysis.RationalMonicConstantNorm (constantValues)
open LeanProofs.IPRA.Analysis.RationalMonicScalarNorm (multiplicationMatrix)
open LeanProofs.IPRA.Analysis.RationalMonicSplitProduct (productRemainder)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.GcdList (zero_dvd)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelCofinalLog (cofinal_weight_guards)
open FinalLevelCofinalPower (integralDenominator integralNumerator piPrecision)
open FinalLevelDifferentNorm (discriminant discriminant_of_cofactor_remainder normMagnitude)
open FinalLevelPlaceCount (fullCount)
open FinalLevelPowerWindow (upper)
open FinalLevelRationalCutoff (roundUp)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal
  farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open PrincipalLevelComputedNorm (principalProduct)
open PrincipalLevelModulus (progressionModulus)
open PrincipalLevelPrimeWindowScan (intervalRow selectInterval)
open PrincipalLevelSplitRoot (betaReal betaImag)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open SelectedLevelFinalPrime (selected_level_at_pi_bracket)

/-! ### The two bounds from one divisibility -/

/-- A divisor of a positive number is positive. -/
private theorem divisor_positive {n : ℕ} {Θ : List (Fm PTm n)} (a c : PTm n)
    (hc : Θ ⊢[PRAAx] le one c) (h : Θ ⊢[PRAAx] dvd a c) : Θ ⊢[PRAAx] a ≐ succ (pred a) := by
  refine .orE (zero_or_succ a) ?_ Prf.hyp0
  have vanishes : ((a ≐ zero) :: Θ) ⊢[PRAAx] c ≐ zero := zero_dvd (dvd_congr_left Prf.hyp0 h.wk)
  exact succ_ne_zero' _ ((Common.pos_of_one_le hc).wk.eqSymm.eqTrans vanishes)

/-- If the norm magnitude of the row `G` modulo `F` divides `q^f`, then
`discriminant F G d f = d^f · |N(G)|²` lies between `1` and `(q·d)^(2·f)`. -/
theorem discriminant_bounds_of_norm_dvd {n : ℕ} {Θ : List (Fm PTm n)} (F G q d f : PTm n)
    (hq : Θ ⊢[PRAAx] le one q) (hd : Θ ⊢[PRAAx] le one d)
    (normDivides : Θ ⊢[PRAAx] dvd (normMagnitude F G f) (pw q f)) :
    Θ ⊢[PRAAx] le one (discriminant F G d f) ⋏
      le (discriminant F G d f) (pw (q*d) (levelPower f)) := by
  let X := normMagnitude F G f
  have powerPositive : Θ ⊢[PRAAx] le one (pw q f) := pw_one_le hq f
  have Xpos : Θ ⊢[PRAAx] X ≐ succ (pred X) := divisor_positive X (pw q f) powerPositive normDivides
  have Xle : Θ ⊢[PRAAx] le X (pw q f) := dvd_le' Xpos normDivides (Common.pos_of_one_le powerPositive)
  have lo : Θ ⊢[PRAAx] le one (pw d f*pw X two) :=
    Common.one_le_mul _ _ (pw_one_le hd f) (pw_one_le (Common.one_le_of_pos Xpos) two)
  have hi₀ : Θ ⊢[PRAAx] le (pw d f*pw X two) (pw (pw d f) two*pw (pw q f) two) :=
    Common.mul_le_mul (le_base_pw Common.one_le_two) (pw_le_pw two Xle)
  have read : Θ ⊢[PRAAx] pw (pw d f) two*pw (pw q f) two ≐ pw (q*d) (levelPower f) :=
    (mul_comm _ _).eqTrans ((pw_mul_bases _ _ _).eqSymm.eqTrans
      ((congrAp2 powF (.eqRefl two) (pw_mul_bases q d f).eqSymm).eqTrans
        ((pw_pow (q*d) f two).eqTrans (congrAp2 powF (mul_comm f two) (.eqRefl _)))))
  exact .andI lo (le_congr (.eqRefl _) read hi₀)

/-- The row data of `discriminant_of_cofactor_remainder` give the divisibility of the norm
magnitude; the twist plays no part in it. -/
theorem norm_dvd_of_cofactor_remainder {n : ℕ} {Θ : List (Fm PTm n)} (F G H q f : PTm n)
    (hf : Θ ⊢[PRAAx] le one f) (len : Θ ⊢[PRAAx] length F ≐ f)
    (hq : Θ ⊢[PRAAx] le one q)
    (fRows : Θ ⊢[PRAAx] rowShape F f zero) (gRows : Θ ⊢[PRAAx] rowShape G f zero)
    (hRows : Θ ⊢[PRAAx] rowShape H f zero)
    (gInt : Θ ⊢[PRAAx] integerMatrix (multiplicationMatrix F G f) f)
    (hInt : Θ ⊢[PRAAx] integerMatrix (multiplicationMatrix F H f) f)
    (constant : Θ ⊢[PRAAx] constantValues
      (LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding.matrix (productRemainder F G H f) f one)
        f (embed scalarZero) (embed (natCode q))) :
    Θ ⊢[PRAAx] dvd (normMagnitude F G f) (pw q f) :=
  (discriminant_of_cofactor_remainder F G H q one f hf len hq (le_refl one) fRows gRows hRows
    gInt hInt constant).andE₂.andE₂

variable {Γ : List (Fm PTm 1)}

/-! ### How the discriminant term enters the target -/

/-- The numerator of the powered target is its value at discriminant term `1` times
`D^(m−1)`. -/
theorem integral_numerator_discriminant_factor (s : Inputs) (x t D T : PTm 1) :
    Γ ⊢[PRAAx] integralNumerator s x t D T ≐
      integralNumerator s x t one T*pw D (pred (nearRank x)) := by
  let b := cofinalBase s x t
  let m := nearRank x
  let f := fullCount s.leftModulus x
  let u := length (fixedPlaces s x t)
  let w := offWeight x (farCutoff s x t) b
  let M := principalProduct s.twist (progressionModulus s.leftModulus s.twist x) b (windowWidth s x t)
  let A := pw b (two*(m*u))*pw w (two*(m*monus f u))
  let Y := pw (M*T) (scaledExponent m f)
  let L := pw D (pred m)
  have unit : Γ ⊢[PRAAx] integralNumerator s x t one T ≐ A*Y :=
    congrMul (.eqRefl A)
      ((congrMul (.eqRefl Y) (pw_base_one (pred m))).eqTrans (Common.mul_one_right Y))
  have split : Γ ⊢[PRAAx] integralNumerator s x t D T ≐ (A*Y)*L := (mul_assoc A Y L).eqSymm
  exact split.eqTrans (congrMul unit.eqSymm (.eqRefl L))

/-! ### The guards give the positivity of the conductor and of the twist -/

theorem conductor_twist_positive (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le one (conductor s.leftModulus x) ⋏ le one s.twist :=
  .andI (cofinal_cutoff_bounds s x t srcF srcG (le_trans (le_add_right _ _) large)).andE₂.andE₁
    (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁)

/-! ### The final level at the three discriminant terms -/

/-- **The final level at the discriminant of a row whose norm divides the conductor power.** The
conclusion of `selected_level_at_pi_bracket` at `D = d^f · |N(G)|²`, the norm taken in the monic
quotient by `F`. -/
theorem selected_level_at_norm_divisor (s : Inputs) (x t F G j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (normDivides : Γ ⊢[PRAAx] dvd (normMagnitude F G (fullCount s.leftModulus x))
      (pw (conductor s.leftModulus x) (fullCount s.leftModulus x)))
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
  intro D
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have positive := conductor_twist_positive s x t srcF srcG principal
  have bounds := discriminant_bounds_of_norm_dvd F G (conductor s.leftModulus x) s.twist
    (fullCount s.leftModulus x) positive.andE₁ positive.andE₂ normDivides
  exact selected_level_at_pi_bracket s x t D j srcF srcG large orig twistDivides bounds.andE₁
    bounds.andE₂ later

/-- **The final level at the discriminant computed from a relative different row and its
cofactor.** The row hypotheses are those of `discriminant_of_cofactor_remainder` at the conductor
`q₁` and the place count `f`; its three positivity hypotheses come from the guards. -/
theorem selected_level_at_cofactor_remainder (s : Inputs) (x t F G H j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (len : Γ ⊢[PRAAx] length F ≐ fullCount s.leftModulus x)
    (fRows : Γ ⊢[PRAAx] rowShape F (fullCount s.leftModulus x) zero)
    (gRows : Γ ⊢[PRAAx] rowShape G (fullCount s.leftModulus x) zero)
    (hRows : Γ ⊢[PRAAx] rowShape H (fullCount s.leftModulus x) zero)
    (gInt : Γ ⊢[PRAAx] integerMatrix (multiplicationMatrix F G (fullCount s.leftModulus x))
      (fullCount s.leftModulus x))
    (hInt : Γ ⊢[PRAAx] integerMatrix (multiplicationMatrix F H (fullCount s.leftModulus x))
      (fullCount s.leftModulus x))
    (constant : Γ ⊢[PRAAx] constantValues
      (LeanProofs.IPRA.Analysis.RationalRowSpanGaussianEmbedding.matrix
        (productRemainder F G H (fullCount s.leftModulus x)) (fullCount s.leftModulus x) one)
      (fullCount s.leftModulus x) (embed scalarZero) (embed (natCode (conductor s.leftModulus x))))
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
  exact selected_level_at_norm_divisor s x t F G j srcF srcG large orig twistDivides
    (norm_dvd_of_cofactor_remainder F G H (conductor s.leftModulus x) (fullCount s.leftModulus x)
      hf len positive.andE₁ fRows gRows hRows gInt hInt constant) later

/-- **The final level at discriminant term `1`.** No hypothesis on the discriminant remains,
because `Dlo` and `Dhi` are trivial at `1`. The target is that of the source proof with the root
discriminant replaced by `1`; it is not the source level. -/
theorem selected_level_at_unit_discriminant (s : Inputs) (x t j : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (twistDivides : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (later : Γ ⊢[PRAAx] le (piPrecision s x) j) :
    let k := piPrecision s x
    let U := integralNumerator s x t one (FinalLevelPiBracket.denominator k)
    let V := integralDenominator s x t (FinalLevelPiBracket.numerator k)
    let E := levelPower (fullCount s.leftModulus x)
    let W := windowWidth s x t
    let Q := progressionModulus s.leftModulus s.twist x
    let p := selectInterval Q (roundUp U V E) (upper U V E W)
    let A := integralNumerator s x t one (FinalLevelPiBracket.piDen j)
    let B := integralDenominator s x t (two*FinalLevelPiBracket.piNum j)
    Γ ⊢[PRAAx] intervalRow p Q (roundUp U V E) (upper U V E W) ⋏
      (betaReal p*betaReal p+betaImag p*betaImag p ≐ p) ⋏
      le A (B*pw p E) ⋏ le (B*pw p E) (A*pw (pw two (succ (succ W))) E) := by
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have positive := conductor_twist_positive s x t srcF srcG principal
  exact selected_level_at_pi_bracket s x t one j srcF srcG large orig twistDivides (le_refl one)
    (pw_one_le (Common.one_le_mul _ _ positive.andE₁ positive.andE₂) _) later

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SelectedLevelDiscriminant
