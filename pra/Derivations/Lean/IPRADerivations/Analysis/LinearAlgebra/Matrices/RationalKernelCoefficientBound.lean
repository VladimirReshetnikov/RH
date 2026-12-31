import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionEntry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedTriangle

/-! # Size of the coefficients of a symmetric regular projector

Row zero of the kernel lists its coefficients. The entry bound for
an orthogonal projector thus bounds every coefficient, including
after multiplication by the order of the group. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total total_pos)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (embed subst_embed scale_bound)
open RationalIndependentColumns (idempotent)
open RationalMetricTraceInequalities (projector_entry)
open RationalSignedInteger (natCode subst_natCode)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f t w : PTm n} {c : PTm 2}

def scaledCoefficient (c : PTm 2) (N t w : PTm n) :=
  multiply (natCode N) (inst2 c t w)

ipra_subst scaledCoefficient [subst_multiply,subst_natCode,subst_inst2]

theorem kernel_coefficient_bound (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pr : Γ ⊢[PRAAx] idempotent (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (sym : Γ ⊢[PRAAx] symmetric (centralKernel c (total q p d f) (args q p d f) w) (total q p d f))
    (ht : Γ ⊢[PRAAx] lt t (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] bounded (embed (scaledCoefficient c N t w)) N one := by
  intro N
  have b := projector_entry pr sym (total_pos d f hq hp) ht
  ipra_rw [kernel_origin c w hq hp ht] at b using [GaussianRationalMetric.subst_bounded,subst_embed]
  exact bound_congr (.eqRefl _) (Common.mul_one_right N) (.eqRefl one) (scale_bound N b)

#print axioms kernel_coefficient_bound

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
