import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianPrescribedDegree
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricPowerDecay
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! # A degree bound from a circle of radius 1 + 1/p

Each block of p degrees halves the error from the geometric
ratio p/(p+1). The common bound B on the larger circle and the
requested denominator Q determine how many blocks are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1030000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianCircleTruncation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCauchyScaledCircle (evaluatedCircle)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength subst_binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {C z B Q p d : PTm n}

def cutoffDegree (p B Q : PTm n) := p * binaryLength (B*succ p*Q)

ipra_subst cutoffDegree [PTm.subst_mul,PTm.subst_succ,subst_binaryLength]

theorem cutoff_payment (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] le (cutoffDegree p B Q) d) :
    Γ ⊢[PRAAx] le (B*succ p*pw p (succ d)*Q) (one*pw (succ p) (succ d)) := by
  let r := binaryLength (B*succ p*Q)
  have decay := GeometricPowerDecay.dyadic_homogeneous p r (succ d) hp (le_trans hd (le_succ_self d))
  have precision := mul_le_mul_right (pw p (succ d)) (binary_length_correct (Γ := Γ) (B*succ p*Q)).andE₁
  exact le_congr (by ipra_ring) (one_mul _).eqSymm (le_trans precision decay)

theorem shorten_error (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one Q)
    (hd : Γ ⊢[PRAAx] le (cutoffDegree p B Q) d)
    (cap : Γ ⊢[PRAAx] evaluatedCircle C (radiusPoint (succ p) p) B one)
    (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate C z) (evaluate (shorten C d) z) one Q :=
  distance_radius_mono _ _ _ _ _ _ (pw_one_le (Common.one_le_succ p) (succ d)) hq
    (cutoff_payment hp hd) (shorten_tail d hp cap hz)

#print axioms cutoff_payment
#print axioms shorten_error

end LeanProofs.IPRA.Analysis.GaussianCircleTruncation
