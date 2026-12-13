import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandTaylor

/-! Any rational quadratic Taylor lower bound at a smaller nonnegative argument gives a finite Gaussian upper bound at the original decay clock. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandDecay

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEulerDecayFactorBounds (original_decay_matches_reciprocal)
open GaussianEulerIntegrandName (decayF decayData decayPoint)
open GaussianEulerDecayMesh (observation)
open GaussianNameEquivalence (cross_symm cross_diagonal_at)
open GaussianPositiveExponentialOrder (argument_and_cutoff_monotone radius_real_representation)
open GaussianPositiveExponentialProduct (positive_scalar_sum)
open GaussianPositiveExponentialTermBound (actual_positive_fraction as_lower_bound)
open GaussianPositiveRationalExponentialDecay (expF inverseData inverseQuery inverse_sample_at degree_in_cutoff)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalLowerBounds (inverse_bound)
open GaussianRationalMetric (bounded qsub comparison_of_cleared)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open GaussianRationalReciprocal (bound_congr bounded_sum)
open GaussianGammaCanonicalExponent (constantF)
open TerminalVacuumJacobiSigmaBandTaylor (numerator denominator quadratic)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse (a b u v A B p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (u*b) (v*a))
    (cap : Γ ⊢[PRAAx] le (A*denominator v) (B*numerator u v)) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianNameReciprocal.nameF expF) p (inverseData a b two)) B A := by
  let K := GaussianRadiusExponentialName.index (a+two) (inverseQuery p)
  let x := radiusPoint a b
  let y := radiusPoint u v
  let s := scalarSum x K
  have arg := comparison_of_cleared _ _ u a v b hv hb
    (radius_real_representation u v hv) (radius_real_representation a b hb)
    (le_congr (mul_comm _ _) (mul_comm _ _) h)
  have traversed := argument_and_cutoff_monotone y x two K (actual_positive_fraction u v hv)
    (actual_positive_fraction a b hb) arg (degree_in_cutoff a two (inverseQuery p))
  have hD : Γ ⊢[PRAAx] le one (denominator v) :=
    Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hv hv)
  have first := comparison_of_cleared _ _ A (numerator u v) B _ hB hD
    (radius_real_representation _ _ hB) (radius_real_representation _ _ hD)
    (le_congr (mul_comm _ _) (mul_comm _ _) cap)
  have small := RationalArgmin.rationalLE_congr (.eqRefl _)
    (congrFst (quadratic u v hv).eqSymm) first
  have floor := as_lower_bound s A B (positive_scalar_sum x K (actual_positive_fraction a b hb))
    (sum_canonical scalarBody (succ K) x) hB (RationalArgmin.transitive small traversed)
  exact bound_congr (inverse_sample_at a b two p).eqSymm (.eqRefl _) (.eqRefl _)
    (inverse_bound s _ _ hA hB floor)

theorem decay (a b u v A B p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hv : Γ ⊢[PRAAx] le one v)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] le (u*b) (v*a))
    (cap : Γ ⊢[PRAAx] le (A*denominator v) (B*numerator u v)) :
    Γ ⊢[PRAAx] bounded (observation a b p) (B*unit p+two*A) (A*unit p) := by
  let F := GaussianNameReciprocal.nameF expF
  let x := observation a b p
  let y := ap2 F p (inverseData a b two)
  have raw := inverse a b u v A B p hb hv hA hB h cap
  have e := cross_symm F decayF _ _ (original_decay_matches_reciprocal a b two hb)
  have err := cross_diagonal_at p e
  have canon := GaussianRadiusExponentialName.sample_canonical (Γ := Γ) constantF
    (GaussianNameBounds.U constantF (decayPoint a b)) p (decayPoint a b)
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right y x canon) (.eqRefl _) (.eqRefl _)
    (bounded_sum y (qsub x y) B A two (unit p) hA (unit_positive p) raw err)

#print axioms inverse
#print axioms decay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandDecay
