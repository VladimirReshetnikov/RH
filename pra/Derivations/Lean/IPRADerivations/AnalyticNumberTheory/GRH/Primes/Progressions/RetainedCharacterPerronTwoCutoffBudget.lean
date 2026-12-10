import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronTwoCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedComparatorHarmonicRetiming
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.ProductBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.TrivialRange
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts

/-! Separate the literal two-cutoff error payments and compute a common
character clock that costs one harmonic allowance unit. -/

set_option autoImplicit false
set_option maxHeartbeats 880000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoffBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (count)
open PrimePowerCutoffTable (retainedCount scanBound)
open ComparatorHarmonicProgressions (harmonicUnit)
open RetainedCharacterPerronAggregate (rowBudget nonprincipalReportObservation)
open RetainedComparatorHarmonicCutoff (rowErrorDenominator)
open RetainedCharacterPerronTwoCutoff (perronValue aggregateDenominator aggregateError twoCutoffError harmonic_gap_of_centered_pair)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedCharacterColumnCancellation (columnPrecision relativeColumnPrecision relative_column_precision_bound)
open RetainedPrimePowerEulerName (clock charClock)
open RawExponentTableProgram (totientT)
open OneSidedReportScaleTerms (reportHT reportJT)
open RetainedRightContourValueTransfer (valueClock weightNumerator)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightScheduledEulerQuotient (comparisonCost)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open RetainedTaylorDegreeBudget (magnitude outerNumerator radius_numerators)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The exact unsmoothing and factorial-mesh numerators, with the actual
character multiplicity and the doubled smaller cutoff. -/
def finiteRowsNumerator (s y h₁ h₂ q D : PTm n) : PTm n :=
  let X := two*y
  count q*(rowBudget s X h₂ X D+two*rowBudget s y h₁ X D)

def finiteRowsDenominator (s y D : PTm n) : PTm n := num 64*rowErrorDenominator (clock s) (two*y) D

/-- Total prime-power row factor multiplying the dyadic column error. -/
def orthogonalityMass (y D : PTm n) : PTm n :=
  let X := two*y
  (retainedCount X+two*retainedCount y)*harmonicDyadicHorizon X D

/-- Compute the required dyadic precision from the actual cutoff tables. -/
def orthogonalityClock (y D : PTm n) : PTm n := succ (binaryLength (orthogonalityMass y D))

private theorem error_expand (s y h₁ h₂ q D r A B : PTm n) :
    let N := finiteRowsNumerator s y h₁ h₂ q D
    let F := finiteRowsDenominator s y D
    let U := pw two r
    Γ ⊢[PRAAx] twoCutoffError s y h₁ h₂ q D r A B ≐
      (N*U+orthogonalityMass y D*F)*B+A*(F*U) := by
  unfold twoCutoffError aggregateError aggregateDenominator finiteRowsNumerator finiteRowsDenominator orthogonalityMass
  ipra_ring

/-- The exact two-cutoff payment follows from the two remaining
analytic and finite-row payments and a computed dyadic clock. -/
theorem two_cutoff_payment (s y h₁ h₂ q D A B T₁ T₂ T : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hD : Γ ⊢[PRAAx] le one D)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₁*U))))
    (rows : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (finiteRowsNumerator s y h₁ h₂ q D*F) (finiteRowsDenominator s y D*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₁+T₂+one) T) :
    let X := two*y
    let r := orthogonalityClock y D
    let F := fact (harmonicDyadicHorizon X D)
    let C := succ (count q)
    Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F)
      ((aggregateDenominator s X D r*B)*(C*(T*harmonicUnit X D))) := by
  intro X r F
  let U := harmonicUnit X D
  let C := succ (count q)
  let N := finiteRowsNumerator s y h₁ h₂ q D
  let E := finiteRowsDenominator s y D
  let R := pw two r
  let K := orthogonalityMass y D
  have hX : Γ ⊢[PRAAx] le two X := by dsimp only [X]; ipra_le 2 * sl hy
  have mesh := comparator_harmonic_geometry two X D Common.one_le_two hX hD
  have half : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds mesh.andE₁ mesh.andE₂).andE₁
  have hK : Γ ⊢[PRAAx] le (two*K) R :=
    le_congr (.eqRefl _) ((pw_succ two (binaryLength K)).eqTrans (mul_comm _ _)).eqSymm
      (mul_le_mul_left two ((binary_length_correct (Γ := Γ) K).andE₁))
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ (count q)
  have hRows : Γ ⊢[PRAAx] le (N*F) (E*(C*(T₂*U))) := rows
  have hAnalytic : Γ ⊢[PRAAx] le (A*F) (B*(C*(T₁*U))) := analytic
  have hExp : Γ ⊢[PRAAx] twoCutoffError s y h₁ h₂ q D r A B ≐ (N*R+K*E)*B+A*(E*R) :=
    error_expand s y h₁ h₂ q D r A B
  change Γ ⊢[PRAAx] le (twoCutoffError s y h₁ h₂ q D r A B*F) ((E*R*B)*(C*(T*U)))
  ipra_le 𝔞 E*𝔞 R*𝔞 B*𝔞 C*𝔞 U*sl allowance + 𝔞 E*𝔞 R*sl hAnalytic + 𝔞 R*𝔞 B*sl hRows +
    𝔞 E*𝔞 B*𝔞 R*𝔞 U*sl hC + 𝔞 E*𝔞 B*𝔞 U*sl hK + 𝔞 E*𝔞 B*𝔞 K*sl half with 𝔞 F * natEq hExp

/-- At the computed orthogonality precision, the literal signed
progression gap needs only the two stated remaining payments and room
for one harmonic allowance unit. -/
theorem harmonic_gap_of_reserved_pair (s y h₁ h₂ q D A B T₁ T₂ T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hy : Γ ⊢[PRAAx] le one y)
    (hh₁ : Γ ⊢[PRAAx] le one h₁) (hh₂ : Γ ⊢[PRAAx] le one h₂)
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q (orthogonalityClock y D))) (charClock s))
    (center : let X := two*y
      let small := perronValue s y h₁ q X D
      Γ ⊢[PRAAx] distanceBounded (perronValue s X h₂ q X D) (qadd small small) A B)
    (analytic : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (A*F) (B*(succ (count q)*(T₁*U))))
    (rows : let X := two*y
      let F := fact (harmonicDyadicHorizon X D)
      let U := harmonicUnit X D
      Γ ⊢[PRAAx] le (finiteRowsNumerator s y h₁ h₂ q D*F) (finiteRowsDenominator s y D*(succ (count q)*(T₂*U))))
    (allowance : Γ ⊢[PRAAx] le (T₁+T₂+one) T) :
    Γ ⊢[PRAAx] ComparatorHarmonicProgressions.harmonicProgressionGap D y q T :=
  harmonic_gap_of_centered_pair s y h₁ h₂ q D (orthogonalityClock y D) A B T hq hy hh₁ hh₂ hD hB hc center
    (two_cutoff_payment s y h₁ h₂ q D A B T₁ T₂ T hy hD analytic rows allowance)

/-- The relative column error uses the logarithmic bound for its harmonic
row. This clock pays the number of rows and that bound for both cutoffs. -/
def relativeOrthogonalityClock (y : PTm n) : PTm n := num 3*blog y+num 11

private theorem exponent_product (c : PTm n) {x y a b : PTm n}
    (hx : Γ ⊢[PRAAx] le x (unit a)) (hy : Γ ⊢[PRAAx] le y (unit b))
    (he : Γ ⊢[PRAAx] a+b ≐ c) : Γ ⊢[PRAAx] le (x*y) (unit c) :=
  le_congr (.eqRefl _) ((pw_add two a b).eqSymm.eqTrans (congrAp2 powF he (.eqRefl two))) (Common.mul_le_mul hx hy)

/-- The harmonic row bound and both retained row counts fit the relative
orthogonality clock, independently of the comparator factorial horizon. -/
theorem relative_orthogonality_payment (y : PTm n) (hy : Γ ⊢[PRAAx] le one y) :
    let X := two*y
    let K := retainedCount X+two*retainedCount y
    Γ ⊢[PRAAx] le (two*(K*succ (blog X))) (unit (relativeOrthogonalityClock y)) := by
  intro X K
  let b := blog y
  have h2 : Γ ⊢[PRAAx] le two (unit one) := le_congr (Common.pw_one two) (.eqRefl _) (le_refl _)
  have hycap : Γ ⊢[PRAAx] le y (unit (succ b)) := le_pw_blog hy
  have hXcap := exponent_product (b+two) h2 hycap (by ipra_ring)
  have cnt (z : PTm n) : Γ ⊢[PRAAx] le (retainedCount z) (succ z*succ z) :=
    LeanProofs.IPRA.Foundations.FilteredEnumerationCode.count_le _ (scanBound z) z
  have kc : Γ ⊢[PRAAx] le K (num 24*(y*y)) := by
    dsimp only [K, X]
    ipra_le sl (cnt (two*y)) + 2 * sl (cnt y) + (11 * 𝔞 y + 3) * sl hy + 7 * 𝔞 y * 𝔞 y
  have kcoef : Γ ⊢[PRAAx] le (num 24) (unit (num 5)) := le_congr (.eqRefl _) (pw_numeral 2 5).eqSymm (by ipra_le 8)
  have kcap := le_trans kc (exponent_product (two*b+num 7) kcoef (exponent_product (two*b+two) hycap hycap (by ipra_ring)) (by ipra_ring))
  have cap : Γ ⊢[PRAAx] le (succ (blog X)) (unit (b+num 3)) :=
    le_trans (by ipra_le sl (blog_le_of_le_pw hXcap) : Γ ⊢[PRAAx] le (succ (blog X)) (b+num 3))
      (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow (b+num 3)))
  exact exponent_product (relativeOrthogonalityClock y) h2
    (exponent_product (num 3*b+num 10) kcap cap (by ipra_ring)) (by dsimp only [relativeOrthogonalityClock, b]; ipra_ring)

private theorem report_character_clock_lower (v q y₀ y H : PTm n)
    (hy₀ : Γ ⊢[PRAAx] le one y₀) (hy : Γ ⊢[PRAAx] le y₀ y)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (num 661+num 8*blog y₀) (charClock (nonprincipalReportObservation v q y H)) := by
  let b := blog y₀; let J := reportJT q y; let h := reportHT y
  let W := two*H*weightNumerator y h; let t := QuarticTaylorBudgets.strictBinaryLength W
  let r := valueClock v y h H; let s := nonprincipalReportObservation v q y H
  have bin : Γ ⊢[PRAAx] le (unit b) y₀ := by
    have e := Common.pos_of_one_le hy₀
    exact le_congr (congrAp1 LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage.logCode e.eqSymm |> fun hh => congrAp2 powF hh (.eqRefl two))
      e.eqSymm (blog_le (pred y₀))
  have ycap : Γ ⊢[PRAAx] le (unit (two*b)) (pw y two) :=
    le_congr ((pw_add two b b).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl two)))
      (Common.pw_two y).eqSymm (Common.mul_le_mul (le_trans bin hy) (le_trans bin hy))
  have hphase : Γ ⊢[PRAAx] le (pw y two) (phaseBudget y h) :=
    le_trans (pw_le_pw_exp (le_trans hy₀ hy) (le_succ_self two)) (le_add_left _ _)
  have wcap : Γ ⊢[PRAAx] le (phaseBudget y h) W := by
    dsimp only [W, weightNumerator]; ipra_le 6 * 𝔞 (phaseBudget y h) * sl hH + 5 * 𝔞 (phaseBudget y h)
  have bits : Γ ⊢[PRAAx] le W (unit t) :=
    le_trans (by ipra_le sl (Common.le_add_monus W one) + 1 : Γ ⊢[PRAAx] le W (two+monus W one))
      (binary_length_correct (two+monus W one)).andE₁
  have hr : Γ ⊢[PRAAx] le (two*b) r := le_trans
    (LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le (le_trans ycap (le_trans hphase (le_trans wcap bits))))
    (le_add_left _ _)
  have mag : Γ ⊢[PRAAx] le (unit (num 11)) (magnitude q J) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_left (unit (num 11)) (Common.one_le_succ q)) (pw_one_le (Common.one_le_succ _) two))
  have outer : Γ ⊢[PRAAx] le one (outerNumerator J) := (radius_numerators J).andE₁
  have deriv : Γ ⊢[PRAAx] le (unit (num 11)) (derivativeCap q J) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul mag outer) outer)
  have mul : Γ ⊢[PRAAx] le (unit (num 12)) (num 448*derivativeCap q J) := by
    have e : Γ ⊢[PRAAx] unit (num 12) ≐ unit (num 11)*two := pw_succ two (num 11)
    exact le_congr e.eqSymm (.eqRefl _) (by ipra_le 448 * sl deriv + 446 * 𝔞 (unit (num 11)))
  have cost : Γ ⊢[PRAAx] le (num 12) (binaryLength (comparisonCost q J)) :=
    LeanProofs.IPRA.Geometry.HypercubeSplit.exp_le_of_pw_le
      (le_trans (le_trans mul (le_add_left _ _)) (binary_length_correct _).andE₁)
  have obs : Γ ⊢[PRAAx] le (two*b+num 19) s := by
    change Γ ⊢[PRAAx] le (two*b+num 19) (succ r+num 6+binaryLength (comparisonCost q J))
    ipra_le sl hr + sl cost
  change Γ ⊢[PRAAx] le (num 661+num 8*b) (charClock s)
  unfold charClock clock RetainedPrimePowerEulerName.shell
  ipra_le 4*sl obs

/-- The actual report observation pays the relative character precision.
The cutoff may be either endpoint of the report interval. -/
theorem report_relative_column_clock (v q y₀ y H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q y₀)
    (hy₀ : Γ ⊢[PRAAx] le one y₀) (hy : Γ ⊢[PRAAx] le y₀ y)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y₀)))
      (charClock (nonprincipalReportObservation v q y H)) := by
  let b := blog y₀
  have ht : Γ ⊢[PRAAx] le (totientT q) (unit (succ b)) :=
    le_trans (le_trans (LeanProofs.IPRA.AnalyticNumberTheory.SieveWeightFacts.phi_le (Common.pos_of_one_le hq)) hqn)
      (le_pw_blog hy₀)
  have clock := relative_column_precision_bound q (relativeOrthogonalityClock y₀) (succ b) ht
  apply le_trans _ (report_character_clock_lower v q y₀ y H hy₀ hy hH)
  unfold phasePrecisionFloor relativeOrthogonalityClock at *
  change Γ ⊢[PRAAx] le (relativeColumnPrecision q (num 3*b+num 11)+num 526) (num 661+num 8*b)
  change Γ ⊢[PRAAx] le (relativeColumnPrecision q (num 3*b+num 11)) (two*succ b+num 120+(num 3*b+num 11)) at clock
  ipra_le sl clock + 3 * 𝔞 b + 2

/-- A single relative orthogonality request fits both actual character clocks,
while their report observations and physical heights remain independent. -/
theorem report_relative_column_clocks (v₁ v₂ q y H₁ H₂ : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hqy : Γ ⊢[PRAAx] le q y)
    (hy : Γ ⊢[PRAAx] le one y)
    (h₁ : Γ ⊢[PRAAx] le one H₁) (h₂ : Γ ⊢[PRAAx] le one H₂) :
    let t := phasePrecisionFloor (relativeColumnPrecision q (relativeOrthogonalityClock y))
    Γ ⊢[PRAAx] le t (charClock (nonprincipalReportObservation v₁ q y H₁)) ⋏
      le t (charClock (nonprincipalReportObservation v₂ q (two*y) H₂)) :=
  .andI (report_relative_column_clock v₁ q y y H₁ hq hqy hy (le_refl y) h₁)
    (report_relative_column_clock v₂ q y (two*y) H₂ hq hqy hy (by ipra_le 𝔞 y) h₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronTwoCutoffBudget
