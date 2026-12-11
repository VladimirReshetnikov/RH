import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtPi
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorPanelSchedule
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtBrackets

/-! Freeze the literal square-root observation. Its rational square
tracks the named π value, while its rational inverse remains exact. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSqrtPiSnapshot

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SquareRootRelationalCandidates (candidate candidate_lower candidate_upper)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (dyadic_monotone)
open GaussianGammaHalfSqrtPi (rootClock)
open GaussianNameEquivalence (point_at)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_scaled_left)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianReconstructionRoots (distance_triangle)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def piAddress (h : PTm n) : PTm n := GaussianGammaHalfSqrtPi.piClock (rootClock h)

def rootNumerator (h : PTm n) : PTm n := candidate (piNumerator (piAddress h)) (piDenominator (piAddress h)) (rootClock h)

def rootDenominator (h : PTm n) : PTm n := unit (rootClock h)

theorem root_readback (h x : PTm n) :
    Γ ⊢[PRAAx] ap2 GaussianGammaHalfSqrtPi.nameF h x ≐ fraction (rootNumerator h) (rootDenominator h) :=
  GaussianGammaHalfSqrtPi.sample_at h x

private theorem bracket (h : PTm n) :
    let A := rootNumerator h
    let B := rootDenominator h
    let C := piNumerator (piAddress h)
    let D := piDenominator (piAddress h)
    Γ ⊢[PRAAx] le (D*(A*A)) (C*(B*B)) ⋏ le (C*(B*B)) (D*(succ A*succ A)) := by
  intro A B C D
  have hD : Γ ⊢[PRAAx] le one D := (pi_guard (Γ := Γ) (piAddress h)).andE₁
  have small := candidate_lower C D (rootClock h) hD
  have big := candidate_upper C D (rootClock h) hD
  change Γ ⊢[PRAAx] le (D*A*A) (C*(B*B)) at small
  change Γ ⊢[PRAAx] le (C*(B*B)) (D*succ A*succ A) at big
  exact .andI (le_congr (by ipra_ring) (.eqRefl _) small) (le_congr (.eqRefl _) (by ipra_ring) big)

theorem root_range (h : PTm n) :
    Γ ⊢[PRAAx] le (rootDenominator h) (rootNumerator h) ⋏ le (rootNumerator h) (two*rootDenominator h) := by
  let A := rootNumerator h
  let B := rootDenominator h
  let C := piNumerator (piAddress h)
  let D := piDenominator (piAddress h)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hB2 := positive_product (Γ := Γ) B B hB hB
  have hd : Γ ⊢[PRAAx] le one D := (pi_guard (Γ := Γ) (piAddress h)).andE₁
  have hc : Γ ⊢[PRAAx] le (two*D) C := (pi_guard (Γ := Γ) (piAddress h)).andE₂
  have upper : Γ ⊢[PRAAx] le C (num 4*D) := pi_sample_upper (piAddress h)
  have first : Γ ⊢[PRAAx] le (D*(two*(B*B))) (D*(succ A*succ A)) := by
    have below := (bracket (Γ := Γ) h).andE₂
    change Γ ⊢[PRAAx] le (C*(B*B)) (D*(succ A*succ A)) at below
    ipra_le (𝔞 B)^2*sl hc+sl below
  have second : Γ ⊢[PRAAx] le (D*(A*A)) (D*((two*B)*(two*B))) := by
    have below := (bracket (Γ := Γ) h).andE₁
    change Γ ⊢[PRAAx] le (D*(A*A)) (C*(B*B)) at below
    ipra_le (𝔞 B)^2*sl upper+sl below
  have ltSquare : Γ ⊢[PRAAx] lt (B*B) (two*(B*B)) := by
    change Γ ⊢[PRAAx] le (succ (B*B)) (two*(B*B))
    ipra_le sl hB2
  have first' := RationalValueBounds.positive_cancel hd first
  have second' := RationalValueBounds.positive_cancel hd second
  exact .andI (Order.le_of_lt_succ (Common.lt_of_sq_lt (lt_of_lt_of_le ltSquare first'))) (Common.le_of_sq_le second')

/-- The square of the literal frozen root differs from the named
π at its underlying phase observation by at most five root units. -/
theorem square_at_root_address (h x : PTm n) :
    let A := rootNumerator h
    let B := rootDenominator h
    Γ ⊢[PRAAx] distanceBounded (fraction (A*A) (B*B)) (ap2 GaussianGammaHalfPiName.nameF (piAddress h) x)
      (num 5) B := by
  intro A B
  let C := piNumerator (piAddress h)
  let D := piDenominator (piAddress h)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hd : Γ ⊢[PRAAx] le one D := (pi_guard (Γ := Γ) (piAddress h)).andE₁
  have bracketLow : Γ ⊢[PRAAx] le (D*(A*A)) (C*(B*B)) := (bracket h).andE₁
  have bracketHigh : Γ ⊢[PRAAx] le (C*(B*B)) (D*(succ A*succ A)) := (bracket h).andE₂
  have upper : Γ ⊢[PRAAx] le A (two*B) := (root_range h).andE₂
  have first : Γ ⊢[PRAAx] le (B*((A*A)*D)) (B*(C*(B*B))+num 5*(B*B)*D) := by
    ipra_le 𝔞 B*sl bracketLow+5*(𝔞 B)^2*𝔞 D
  have last : Γ ⊢[PRAAx] le (B*(C*(B*B))) (B*((A*A)*D)+num 5*D*(B*B)) := by
    ipra_le 𝔞 B*(sl bracketHigh+2*𝔞 D*sl upper+𝔞 D*sl hB)
  have read : Γ ⊢[PRAAx] ap2 GaussianGammaHalfPiName.nameF (piAddress h) x ≐ fraction C D :=
    (pi_sample_at (piAddress h) x).eqTrans (GaussianEulerDecayFactorBounds.fraction_is_radius_point C D hd).eqSymm
  exact distance_congr (.eqRefl _) read.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianGammaHalfWallisRate.fraction_distance (A*A) (B*B) C D (num 5) B
      (positive_product _ _ hB hB) hd hB first last)

theorem square_at_pi_sample (h p x : PTm n) :
    let A := rootNumerator h
    let B := rootDenominator h
    Γ ⊢[PRAAx] distanceBounded (fraction (A*A) (B*B)) (ap2 GaussianGammaHalfPiName.nameF p x)
      (num 6*unit p+B) (B*unit p) := by
  intro A B
  let P := unit p
  let a := piAddress h
  let U := unit a
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hU := unit_positive (Γ := Γ) a
  have hP := unit_positive (Γ := Γ) p
  have earlier : Γ ⊢[PRAAx] le B U := dyadic_monotone _ _ (le_add_right _ _)
  have raw := point_at (Γ := Γ) GaussianGammaHalfPiName.nameF x a p (GaussianGammaHalfPiName.name_regular x)
  have radius : Γ ⊢[PRAAx] le ((U+P)*(P*B)) ((B+P)*(U*P)) := by
    ipra_le (𝔞 P)^2*sl earlier
  have clock := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hU hP)
    (positive_product _ _ hP hB) radius raw
  have joined := distance_triangle_scaled_left hB hP (square_at_root_address h x) clock
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold P; ipra_ring) (mul_comm P B) joined

#print axioms root_range
#print axioms square_at_root_address
#print axioms square_at_pi_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaSqrtPiSnapshot
