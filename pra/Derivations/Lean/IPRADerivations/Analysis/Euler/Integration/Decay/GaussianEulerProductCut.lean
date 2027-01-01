import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayLowerCut
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianFiniteExponentialReciprocal
import IPRADerivations.Analysis.Exponential.Estimates.Shells.GaussianRationalDyadicDecay
import IPRADerivations.Analysis.Names.Approximation.GaussianSampleBounds
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Analysis.Names.Rates.Transport.GaussianNamedRateTransport

/-! # Combining a lower dyadic cut with a finite reciprocal

The two factors approximate exp(−S/Q) and exp(−U/V). A representative
of the first exponential has all samples in the unit disk, and the
second rational factor is itself in that disk. Thus the product error
is bounded by the sum of the individual errors. The target may be any
name proved equivalent to the product of the original exponentials.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.Analysis.GaussianEulerProductCut

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply)
open GaussianEulerDecayLowerCut (numerator)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianEuclideanDistanceName (pointCN)
open GaussianFiniteExponentialLower (bottom top numerator_positive denominator_le_numerator)
open GaussianFiniteExponentialReciprocal (cutoff)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_symm cross_data_congr)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedMultiplyRate (sampleBound leadingNumerator)
open GaussianNamedRateTransport (transport)
open GaussianRationalHorner (positive_product)
open GaussianSampleBounds (constant_samples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_samples (U V K : PTm n) (hV : Γ ⊢[PRAAx] le one V) :
    Γ ⊢[PRAAx] sampleBound constantF (radiusPoint (bottom U V K) (top U V K)) one := by
  have ht := numerator_positive U K hV
  exact constant_samples _ _ (bounded_radius_mono _ _ _ _ _ ht (le_refl _)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm (denominator_le_numerator U K hV))
    (radius_bounded _ _ ht))

theorem decay_samples (S Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] sampleBound GaussianShellDecay.decayF (GaussianShellDecay.data S Q) one := by
  ipra_enter with [hQ] using [GaussianShellDecay.subst_data]
  exact GaussianShellDecay.decay_one (Syn.shift S) _ (var 0) hQ

theorem rate (U V S Q K p : PTm n) {g : PR 2} {z : PTm n}
    (hV : Γ ⊢[PRAAx] le one V) (hQ : Γ ⊢[PRAAx] le one Q) (hK : Γ ⊢[PRAAx] le (cutoff U p) K)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF decayF decayF) g
      (multiplyData decayF decayF (decayData U V) (decayData S Q)) z) :
    Γ ⊢[PRAAx] independentRate constantF g
      (radiusPoint (numerator S Q p * bottom U V K) (unit p * top U V K)) z (num 4) (unit p) := by
  let a := radiusPoint (numerator S Q p) (unit p)
  let b := radiusPoint (bottom U V K) (top U V K)
  have hp := unit_positive (Γ := Γ) p
  have hu : Γ ⊢[PRAAx] pointCN decayF (decayData U V) :=
    GaussianRadiusExponentialName.name_regular _ _ _ (GaussianGammaFiniteApproximantName.exponential_input
      _ (decayPoint U V) (constant_regular _))
  have hs := GaussianShellDecay.decay_fast S Q hQ
  have eq : Γ ⊢[PRAAx] crossEquivalent GaussianShellDecay.decayF decayF
      (GaussianShellDecay.data S Q) (decayData S Q) :=
    GaussianEulerDecayFactorBounds.original_decay_matches_reciprocal S Q S hQ
  have left := transport _ _ constantF _ _ _ a _ _ _ hp (GaussianEulerDecayLowerCut.rate S Q p hQ)
    (cross_refl _ _ (constant_regular _)) eq
  have right := GaussianFiniteExponentialReciprocal.rate U V K p hV hK
  have raw := GaussianNamedMultiplyRate.independent_rate constantF constantF GaussianShellDecay.decayF decayF
    a b _ _ _ _ _ _ _ _ hp hp (constant_regular _) (constant_regular _) hs hu
    (reciprocal_samples U V K hV) (decay_samples S Q hQ) left right
  have product := cross_trans _ _ _ _ _ _
    (GaussianNameRingLaws.multiply_commutative _ _ _ _ hs hu)
    (cross_trans _ _ _ _ _ _ (NameTactics.multiply_cross (cross_refl _ _ hu) eq) h)
  have exactPoint := cross_data_congr _ _ _ _ _ _ (.eqRefl _)
    (radius_multiply _ _ _ _ hp (numerator_positive U K hV)) (NameTactics.constant_mul_cross a b)
  have ht := positive_product _ _ hp hp
  have combined := transport _ _ constantF g _ _ _ _ _ _ ht raw
    (cross_symm _ _ _ _ exactPoint) (cross_symm _ _ _ _ product)
  exact GaussianNamedRateRadius.weaken _ _ _ _ _ _ _ _ ht hp
    (le_of_eq_add (d := zero) (by unfold leadingNumerator; ipra_ring)) combined

/-- Two extra binary places suffice, uniformly in both rational times. -/
theorem dyadic (U V S Q K p : PTm n) {g : PR 2} {z : PTm n}
    (hV : Γ ⊢[PRAAx] le one V) (hQ : Γ ⊢[PRAAx] le one Q)
    (hK : Γ ⊢[PRAAx] le (cutoff U (succ (succ p))) K)
    (h : Γ ⊢[PRAAx] crossEquivalent (multiplyF decayF decayF) g
      (multiplyData decayF decayF (decayData U V) (decayData S Q)) z) :
    let k := succ (succ p)
    Γ ⊢[PRAAx] independentRate constantF g
      (radiusPoint (numerator S Q k * bottom U V K) (unit k * top U V K)) z one (unit p) := by
  refine GaussianNamedRateRadius.weaken _ _ _ _ _ _ _ _ (unit_positive _) (unit_positive p) ?_
    (rate U V S Q K (succ (succ p)) hV hQ hK h)
  apply le_of_eq_add (d := zero)
  exact (congrMul (.eqRefl _) ((pw_succ two (succ p)).eqTrans
    (congrMul (pw_succ two p) (.eqRefl _)))).eqTrans (by unfold unit; ipra_ring)

#print axioms reciprocal_samples
#print axioms decay_samples
#print axioms rate
#print axioms dyadic

end LeanProofs.IPRA.Analysis.GaussianEulerProductCut
