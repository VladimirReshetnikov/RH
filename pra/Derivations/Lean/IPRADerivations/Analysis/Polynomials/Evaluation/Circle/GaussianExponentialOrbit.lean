import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialObservations
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! # Reading exponential sums on an orbit of rational rotations

The same evaluated sum supplies all samples of the circle. The
exponential index used to read the values can exceed the index
used to choose the polynomial and its sampling grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianBalancedRadiusSyntax (unit unit_positive subst_unit)
open GaussianExponentialPolynomialSum (values subst_values)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def readData (K N x k l : PTm n) := pairT (pairT K N) (pairT x (circleRows k l))

def reading (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  point (values f (fstT a) (sndT a) (fstT b) (entry (sndT b) (var 0)))

ipra_subst readData [subst_pairT,subst_circleRows]

theorem reading_at (f : PTm 2) (K N x k l i : PTm n) :
    Γ ⊢[PRAAx] inst2 (reading f) i (readData K N x k l) ≐
      point (values f K N x (entry (circleRows k l) i)) := by
  ipra_eval! [reading,readData,subst_point,subst_values,subst_entry]

theorem exact_observations (f : PTm 2) (K N x k l Q : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] observations f (reading f) K N x k l (readData K N x k l) zero Q := by
  unfold observations
  ipra_enter [hi] with [hq] using [subst_readData,subst_unit,PTm.subst_succ,subst_distanceBounded,
    subst_point,subst_values,subst_entry,subst_circleRows,subst_inst2]
  exact distance_congr (.eqRefl _) (reading_at f _ _ _ _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (MetricTactics.distance_refl hq)

#print axioms reading_at
#print axioms exact_observations

end LeanProofs.IPRA.Analysis.GaussianRationalOrbitMoments
