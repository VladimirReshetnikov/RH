import IPRADerivations.Analysis.Optimization.RationalIntervalMaximum
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCauchyCoefficientBound
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianCircularMean
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics

/-! # A unit-circle sample exceeding a coefficient threshold

Select a maximal squared modulus on the finite orbit used to bound one
coefficient. If this coefficient exceeds a rational threshold, the
selected evaluation reaches that threshold. A coefficient equal to one
gives a fixed margin, even after perturbing the selected value. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCoefficientPeak

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskBlaschkeCircularMean (evaluationBody evaluation_at)
open CountedDiskCauchyPolynomialError (depth)
open CountedDiskPoissonGeometricError (samples sampleCount)
open CountedDiskPoissonPolynomialError (precision)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalHorner (canonical canonical_congr evaluate)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_upper_order)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalMetric (qnormSq subst_qnormSq squaredTolerance bounded distanceBounded)
open GaussianRationalPowerAlgebra (norm_one)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalSyntheticDivision (qone qone_canonical)
open PrimeRemainderCauchyCoefficientBound (circleCap coefficient_bound_from_circle)
open PrimeRemainderCauchyCoefficientMean (orbitPrecision)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalIntervalMaximum (point in_range upper attained)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def index (C a T : PTm n) :=
  point (qnormSq evaluationBody) zero (sampleCount a) (pairT C (samples a T))

def winner (C a T : PTm n) := entry (samples a T) (index C a T)

def accuracy (C d e A B : PTm n) :=
  orbitPrecision d (precision C d (GaussianRationalSlackRemoval.precision (coefficient C d e) A B one))

def node (C d e A B : PTm n) := winner C (depth d) (accuracy C d e A B)

ipra_subst index
ipra_subst winner
ipra_subst accuracy
ipra_subst node

theorem index_lt (C a T : PTm n) :
    Γ ⊢[PRAAx] lt (index C a T) (sampleCount a) :=
  (in_range (r := zero) (N := sampleCount a) (qnormSq evaluationBody)
    (pairT C (samples a T)) (unit_positive _)).andE₂

theorem node_unit (C d e A B : PTm n) :
    Γ ⊢[PRAAx] canonical (node C d e A B) ⋏ qnormSq (node C d e A B) ≐ fraction one one :=
  orbit_entry_unit (rotation (depth d) (accuracy C d e A B)) (sampleCount (depth d)) _
    (index_lt C (depth d) (accuracy C d e A B)) (rotation_unit _ _)

theorem maximal (C a T i : PTm n) (hi : Γ ⊢[PRAAx] lt i (sampleCount a)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (evaluate C (entry (samples a T) i)))
      (qnormSq (evaluate C (winner C a T))) := by
  let f := qnormSq evaluationBody
  let x := pairT C (samples a T)
  have h := rationalLE_congr (.eqRefl _) (attained (r := zero) (N := sampleCount a) f x (unit_positive _))
    (upper f x (zero_le i) hi)
  have read (j : PTm n) : Γ ⊢[PRAAx] inst2 f j x ≐ qnormSq (evaluate C (entry (samples a T) j)) := by
    simp only [f,x,inst2,subst_qnormSq]
    exact qnormSq_congr (evaluation_at C (samples a T) j)
  exact rationalLE_congr (read i) (read (index C a T)) h

theorem cap_of_winner (C a T A B : PTm n)
    (h : Γ ⊢[PRAAx] bounded (evaluate C (winner C a T)) A B) :
    Γ ⊢[PRAAx] circleCap C a T A B := by
  unfold circleCap
  ipra_enter [hi] with [h]
  exact transitive (maximal (Syn.shift C) (Syn.shift a) (Syn.shift T) _ hi) h

theorem peak_lower (C d e A B : PTm n) (hb : Γ ⊢[PRAAx] le one B)
    (hc : Γ ⊢[PRAAx] length C ≐ succ d) (he : Γ ⊢[PRAAx] lt e (succ d))
    (can : Γ ⊢[PRAAx] canonical (coefficient C d e))
    (large : Γ ⊢[PRAAx] neg (bounded (coefficient C d e) A B)) :
    Γ ⊢[PRAAx] lower (evaluate C (node C d e A B)) A B := by
  ipra_cases (RationalArgmin.total (qnormSq (evaluate C (node C d e A B)))
    (squaredTolerance A B)) as [small,enough] with [hb,hc,he,can,large]
  · have cap := cap_of_winner C (depth d) (accuracy C d e A B) A B small
    exact .botE _ (large.impE (coefficient_bound_from_circle C d e A B hb hc he can cap))
  · exact enough

theorem unit_coefficient_peak (C d e : PTm n) (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (he : Γ ⊢[PRAAx] lt e (succ d)) (h : Γ ⊢[PRAAx] coefficient C d e ≐ qone) :
    Γ ⊢[PRAAx] lower (evaluate C (node C d e (num 3) (num 4))) (num 3) (num 4) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := by ipra_pos
  have u : Γ ⊢[PRAAx] lower (coefficient C d e) one one :=
    rationalLE_congr (RationalNonnegativePowers.fraction_congr (one_mul one) (one_mul one)).eqSymm
      ((qnormSq_congr h).eqTrans norm_one).eqSymm (RationalArgmin.reflexive (fraction one one))
  refine peak_lower C d e _ _ h4 hc he (canonical_congr h qone_canonical) ?_
  ipra_enter [cap] with [u,h4]
  have bad := lower_upper_order _ one one (num 3) (num 4) (le_refl _) h4 u cap
  exact lt_irrefl (num 3) _ (le_congr (one_mul (num 4)) (Common.mul_one_right (num 3)) bad)

theorem perturbed_peak (C d e z : PTm n) (hc : Γ ⊢[PRAAx] length C ≐ succ d)
    (he : Γ ⊢[PRAAx] lt e (succ d)) (h : Γ ⊢[PRAAx] coefficient C d e ≐ qone)
    (err : Γ ⊢[PRAAx] distanceBounded (evaluate C (node C d e (num 3) (num 4))) z one (num 4)) :
    Γ ⊢[PRAAx] lower z two (num 4) :=
  lower_after_error _ _ two one (num 4) (le_refl _) (by ipra_pos)
    (lower_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (unit_coefficient_peak C d e hc he h)) err

#print axioms index_lt
#print axioms node_unit
#print axioms maximal
#print axioms cap_of_winner
#print axioms peak_lower
#print axioms unit_coefficient_peak
#print axioms perturbed_peak

end LeanProofs.IPRA.Analysis.GaussianCoefficientPeak
