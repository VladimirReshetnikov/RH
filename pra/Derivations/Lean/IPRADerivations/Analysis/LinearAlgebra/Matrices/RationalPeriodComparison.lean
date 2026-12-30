import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedCover
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodApproximation
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianRotationProfiles
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianReproducingSum

/-! # Kernel comparison from a scalar sum and period rows

Use a common circle of rotations at every inner index. The
central values factor through the chosen sample. The other
kernel is tested against a row combination of the same period
matrix at every rotation. -/

set_option autoImplicit false
set_option maxHeartbeats 2630000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianBalancedRadiusSyntax (unit)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded qnormSq squaredTolerance)
open GaussianRationalOrbitMoments (profiles profile_errors sharedPrecision samples_exceed_degree)
open GaussianRootSchedule (binaryLength)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRationalRelativeNormAlgebra (kernelTest centralTerms fixedKernel
  fixed_error reproducing_error)
open RationalArgmin (rationalLE)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {P U W C g t I V a f b r F R : PTm 2}
  {J p k j M x L S Y m B T d A Q D E H : PTm n}

theorem kernel_test_of_profiles
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] lt j k)
    (ha : Γ ⊢[PRAAx] le one A) :
    let h := binaryLength d
    let N := unit (succ h)
    let z := pairT N x
    let l := sharedPrecision F M z d h Q
    let y := pairedValue Y (pairedPeak Y m j) j
    (Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y)) →
    (Γ ⊢[PRAAx] coveredSums P U W C g t I V N M x L S Y m j B T) →
    (Γ ⊢[PRAAx] fixedKernel U a t N M x) →
    (Γ ⊢[PRAAx] profiles P t a f r F M x d h l A Q D) →
    (Γ ⊢[PRAAx] le (ap2 (sumF r) M z * (num 3*A) * (L*T)) ((two*S*B)*(D*Q))) →
    (Γ ⊢[PRAAx] centralTerms f b M z y) →
    (Γ ⊢[PRAAx] bounded y H one) →
    (Γ ⊢[PRAAx] distanceBounded qone (sum (qmul b a) M z) E (L*T)) →
    (Γ ⊢[PRAAx] le (H*E) (two*S*B)) →
    (Γ ⊢[PRAAx] periodErrors P W t R J p k j N M x (two*(two*S)*B) (L*T)) →
    (Γ ⊢[PRAAx] kernelTest P U W C g t N M x L y y S B T) := by
  intro h N z l y high cover fixed rows fit center cap scalar room periods
  have pos := Common.one_le_mul _ _ hl ht
  have recover := reproducing_error pos center cap scalar room
  have err := profile_errors hq (samples_exceed_degree d) ha rows
  refine .andI (comparisons_of_cover ht high cover) (.andI
    (fixed_error ht hl hd hq fixed recover err ?_)
    (bound_congr (.eqRefl _) (mul_assoc _ _ _).eqSymm (.eqRefl _) (period_error_bound pos hj periods)))
  dsimp only [z,N] at fit
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (unit (succ h)) fit)

#print axioms kernel_test_of_profiles

end LeanProofs.IPRA.Analysis.RationalColumnPeak
