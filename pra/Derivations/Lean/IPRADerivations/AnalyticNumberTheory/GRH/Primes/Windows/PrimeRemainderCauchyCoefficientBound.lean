import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCauchyCoefficientMean
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.GaussianRationalSlackRemoval

/-! Sharp Cauchy bounds on original finite rational polynomial
coefficients from their computed rational unit-circle evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyCoefficientBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskCauchyPolynomialError (depth)
open CountedDiskPoissonGeometricError (samples sampleCount subst_samples subst_sampleCount)
open CountedDiskPoissonPolynomialError (precision)
open CountedDiskPoissonPolynomialMean (evaluationData subst_evaluationData)
open CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalCoefficientRecursion (inversePoint)
open GaussianRationalConjugation (point_bound)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_scale norm_from_distance_same)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (canonical positive_product evaluate)
open GaussianRationalMetric (bounded subst_bounded qnormSq)
open GaussianRationalPowerAlgebra (unit_bounded unit_power)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open PrimeRemainderCauchyCoefficientMean (kernel coefficientWeight orbitPrecision paidMean paid_coefficient_mean)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def circleCap (C a T A D : PTm n) : Fm PTm n :=
  let S := samples a T
  let m := sampleCount a
  .all (lt (var 0) (Syn.shift m) ⟶
    bounded (evaluate (Syn.shift C) (entry (Syn.shift S) (var 0))) (Syn.shift A) (Syn.shift D))

theorem mean_bound (C a T e A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] circleCap C a T A D) :
    Γ ⊢[PRAAx] bounded (kernel.polynomialMean C (samples a T) e (sampleCount a)) A D := by
  let S := samples a T
  let m := sampleCount a
  let Y := evaluationData C S e
  let f := kernel.evaluationBody
  have rows : Γ ⊢[PRAAx] summandsBounded f m Y A D := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let a' := Syn.shift a
    let t' := Syn.shift T
    let E := Syn.shift e
    let P := Syn.shift C
    let R := Syn.shift A
    let B := Syn.shift D
    let ξ := entry (samples a' t') (var 0)
    have index : Δ ⊢[PRAAx] lt (var 0) (sampleCount a') := by
      simpa only [Δ,m,a',Syn.shift,subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
    have hB : Δ ⊢[PRAAx] le one B := by simpa [Δ,B,Fm.shift,Syn.shift] using hD.shift.wk
    have u : Δ ⊢[PRAAx] qnormSq ξ ≐ GaussianEuclideanDistanceName.fraction one one :=
      (orbit_entry_unit (rotation a' t') (sampleCount a') (var 0) index (rotation_unit a' t')).andE₂
    have bw : Δ ⊢[PRAAx] bounded (coefficientWeight ξ E) one one :=
      point_bound _ one one (le_refl one) (unit_bounded _ (unit_power ξ E u))
    have val : Δ ⊢[PRAAx] bounded (evaluate P ξ) R B := by
      have raw : Δ ⊢[PRAAx] bounded (evaluate P (entry (Syn.shift S) (var 0))) R B := hc.allOpen.wk.impE Prf.hyp0
      simpa only [ξ,S,a',t',Syn.shift,subst_samples] using raw
    have weighted := bounded_product_one_left hB bw val
    have read := kernel.evaluation_at (Γ := Δ) P (samples a' t') E (var 0)
    have bound := bound_congr read.eqSymm (one_mul R) (.eqRefl _) weighted
    simpa only [Δ,Y,S,P,a',t',E,R,B,Syn.shift,subst_evaluationData,subst_samples] using bound
  have sumB := uniform_sum_bound f m Y A D hD rows
  have hm : Γ ⊢[PRAAx] le one m := unit_positive _
  let z := kernel.polynomialMean C S e m
  have norm : Γ ⊢[PRAAx] bounded z (one*(m*A)) (m*D) :=
    bounded_product (inversePoint m) (sum f m Y) one m (m*A) D hm hD
      (GaussianRationalDivisionByNatural.inverse_bound m hm) sumB
  have pay : Γ ⊢[PRAAx] le ((one*(m*A))*D) (A*(m*D)) :=
    le_congr (by dsimp only [m]; ipra_ring) (.eqRefl _) (le_refl (A*(m*D)))
  exact bounded_radius_mono z (one*(m*A)) (m*D) A D (positive_product _ _ hm hD) hD pay norm

/-- Only one computed orbit precision is needed to remove the
roundoff and recover a sharp rational coefficient bound. -/
theorem coefficient_bound_from_circle (C d e A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (he : Γ ⊢[PRAAx] lt e (succ d))
    (can : Γ ⊢[PRAAx] canonical (coefficient C d e))
    (cap : let k := GaussianRationalSlackRemoval.precision (coefficient C d e) A D one
      Γ ⊢[PRAAx] circleCap C (depth d) (orbitPrecision d (precision C d k)) A D) :
    Γ ⊢[PRAAx] bounded (coefficient C d e) A D := by
  let c := coefficient C d e
  let k := GaussianRationalSlackRemoval.precision c A D one
  let y := paidMean C d e k
  let B := unit k*D
  have hk := unit_positive (Γ := Γ) k
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ hk hD
  have avg : Γ ⊢[PRAAx] bounded y A D := mean_bound C _ _ e A D hD cap
  have near := distance_radius_scale hk hD
    (distance_symmetric _ _ _ _ hk (paid_coefficient_mean C d e k hC he can))
  have scaled : Γ ⊢[PRAAx] bounded y (A*unit k) B :=
    bounded_radius_mono _ _ _ _ _ hD hB (le_of_eq_add (d := zero) (by dsimp only [B]; ipra_ring)) avg
  have slack := norm_from_distance_same hB near scaled
  apply GaussianRationalSlackRemoval.slack_removal_at c A D one hD
  exact bound_congr (.eqRefl _) (add_comm _ _) (mul_comm _ _) slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyCoefficientBound
