import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalGaussianCoefficient

/-! Bounds for all retained physical Gaussian coefficients on a fixed
finite head. Clock choices can use the largest retained index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianUniformCoefficientBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRadiusExponentialLipschitzRate (factor)
open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open TwistThetaPiFrozenArgument (scaleRadius)
open TwistThetaReciprocalGaussianCoefficient (coefficientError coefficientUnits)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def argumentCost (A x : PTm n) : PTm n := factor (scaleRadius (A*A) x)*(A*A)

def spatialError (p h q A x : PTm n) : PTm n :=
  let β := rootDenominator h
  let H := unit q
  let M := β*H
  ((num 8*(num 6*H+β)*(A*A)*H+argumentCost A x*M)*unit p+num 22*M*H)

def massError (r h L : PTm n) : PTm n := L*(unit r+unit h)+num 6*unit h

def massUnits (r h : PTm n) : PTm n := unit r*unit h

def reciprocalError (p r h q A x L : PTm n) : PTm n :=
  two*massError r h L*coefficientUnits p h q+L*coefficientError p h q A x*massUnits r h

def reciprocalUnits (p r h q : PTm n) : PTm n := massUnits r h*coefficientUnits p h q

theorem argument_cost_monotone (A K x : PTm n) (small : Γ ⊢[PRAAx] le A K) :
    Γ ⊢[PRAAx] le (argumentCost A x) (argumentCost K x) := by
  have square := sq_le_sq small
  have radii : Γ ⊢[PRAAx] le (scaleRadius (A*A) x) (scaleRadius (K*K) x) := mul_le_mul_right _ square
  have expo : Γ ⊢[PRAAx] le (factor (scaleRadius (A*A) x)) (factor (scaleRadius (K*K) x)) :=
    GaussianFactorBudget.power_monotone_length _ _ _ (by ipra_le 2) radii
  exact Common.mul_le_mul expo square

theorem spatial_error_monotone (p h q A K x : PTm n) (small : Γ ⊢[PRAAx] le A K) :
    Γ ⊢[PRAAx] le (spatialError p h q A x) (spatialError p h q K x) := by
  let B := rootDenominator h
  let H := unit q
  let P := unit p
  have costs := argument_cost_monotone A K x small
  have square := sq_le_sq small
  change Γ ⊢[PRAAx] le ((num 8*(num 6*H+B)*(A*A)*H+argumentCost A x*(B*H))*P+num 22*(B*H)*H)
    ((num 8*(num 6*H+B)*(K*K)*H+argumentCost K x*(B*H))*P+num 22*(B*H)*H)
  ipra_le 𝔞 P*𝔞 H*(8*(6*𝔞 H+𝔞 B)*sl square+𝔞 B*sl costs)

theorem coefficient_error_monotone (p h q A K x : PTm n) (small : Γ ⊢[PRAAx] le A K) :
    Γ ⊢[PRAAx] le (coefficientError p h q A x) (coefficientError p h q K x) := by
  let B := rootDenominator h
  let H := unit q
  let P := unit p
  have costs := argument_cost_monotone A K x small
  have square := sq_le_sq small
  change Γ ⊢[PRAAx] le ((num 8*(num 4*(num 6*H+B))*(A*A)*H+argumentCost A x*(B*H))*P+num 22*(B*H)*H)
    ((num 8*(num 4*(num 6*H+B))*(K*K)*H+argumentCost K x*(B*H))*P+num 22*(B*H)*H)
  ipra_le 𝔞 P*𝔞 H*(32*(6*𝔞 H+𝔞 B)*sl square+𝔞 B*sl costs)

theorem reciprocal_error_monotone (p r h q A K x L : PTm n) (small : Γ ⊢[PRAAx] le A K) :
    Γ ⊢[PRAAx] le (reciprocalError p r h q A x L) (reciprocalError p r h q K x L) := by
  have costs := coefficient_error_monotone p h q A K x small
  unfold reciprocalError
  ipra_le 𝔞 L*𝔞 (massUnits r h)*sl costs

theorem coefficient_units_positive (p h q : PTm n) :
    Γ ⊢[PRAAx] le one (coefficientUnits p h q) := by
  have hB : Γ ⊢[PRAAx] le one (rootDenominator h) := unit_positive _
  have hH := unit_positive (Γ := Γ) q
  exact positive_product _ _ (positive_product _ _ (positive_product _ _ hB hH) hH) (unit_positive p)

theorem reciprocal_units_positive (p r h q : PTm n) :
    Γ ⊢[PRAAx] le one (reciprocalUnits p r h q) :=
  positive_product _ _ (positive_product _ _ (unit_positive r) (unit_positive h)) (coefficient_units_positive p h q)

#print axioms spatial_error_monotone
#print axioms reciprocal_error_monotone

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianUniformCoefficientBudget
