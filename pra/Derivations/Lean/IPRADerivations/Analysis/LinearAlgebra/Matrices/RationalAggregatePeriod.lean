import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeriodResidual

/-! # One period approximation for a whole rotation average

The period functional is needed only on the double sum. Compare
that sum with one pair of rational rows before projecting onto the
kernel. Individual angular slices need not be periods. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianRationalDistanceOrder (distance_radius_mono_same)
open GaussianRationalMetric (bounded distanceBounded)
open RationalInnerInverse (kernel)
open RationalMatrixAlgebra (smallEntries matMul)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J Z R p k j H A E B T w : PTm n}

def periodEstimate (J p k j Z R w A E T : PTm n) :=
  smallEntries (matSub Z (matMul R J (one*two) p k) (one*two) k) (one*two) k E T ⋏
    distanceBounded w (pairedValue (samples Z J (one*two) p k) zero j) A T

ipra_subst periodEstimate

theorem aggregate_period_bound (ht : Γ ⊢[PRAAx] le one T) (hj : Γ ⊢[PRAAx] lt j k)
    (hk : Γ ⊢[PRAAx] smallEntries (kernel J p k) k k H one)
    (room : Γ ⊢[PRAAx] le (A+two*(k*(E*H))) B)
    (h : Γ ⊢[PRAAx] periodEstimate J p k j Z R w A E T) :
    Γ ⊢[PRAAx] bounded w B T :=
  bounded_of_period ht (le_refl one) hj
    (distance_radius_mono_same ht room (period_fit ht hk (le_refl one) hj h.andE₁ h.andE₂))

#print axioms aggregate_period_bound

end LeanProofs.IPRA.Analysis.RationalColumnPeak
