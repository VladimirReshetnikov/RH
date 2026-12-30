import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFixedKernelSum
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianCountedDistance
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianWeightedError

/-! # Two contributions to the error for a fixed kernel

The first error measures how well the weighted central values
recover the target. The second measures the deviation of the
rotation sums from the corresponding central values times N.
Only this second contribution is multiplied by the weight bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (timesCount count_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A t a f g : PTm 2}
  {w N M x E Q D L S B T : PTm n}

theorem fixed_error
    (ht : Γ ⊢[PRAAx] le one T) (hl : Γ ⊢[PRAAx] le one L)
    (hd : Γ ⊢[PRAAx] le one D) (hq : Γ ⊢[PRAAx] le one Q)
    (fixed : Γ ⊢[PRAAx] fixedKernel A a t N M x)
    (center : Γ ⊢[PRAAx] distanceBounded w (sum (qmul f a) M (pairT N x)) (two*S*B) (L*T))
    (errors : Γ ⊢[PRAAx] weightedErrors f (rotationTotal P t) a g N M (pairT N x) E Q D)
    (fit : Γ ⊢[PRAAx] le (ap2 (sumF g) M (pairT N x) * E * (L*T)) (N*(two*S*B)*(D*Q))) :
    Γ ⊢[PRAAx] distanceBounded (timesCount N w) (kernelSum P A t N M x)
      (N*(two*(two*S))*B) (L*T) := by
  have pos := Common.one_le_mul _ _ hl ht
  have c := count_distance N pos center
  have r := distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hd hq) pos fit
    (weighted_errors hd hq errors)
  exact distance_congr (.eqRefl _) (kernelSum_fixed P fixed).eqSymm
    (by ipra_ring) (.eqRefl _) (distance_triangle_same _ _ _ _ _ _ pos c r)

#print axioms fixed_error

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
