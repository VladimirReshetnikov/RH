import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMinorExponentialSum
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianRotationEnergy
import IPRADerivations.Analysis.Polynomials.Evaluation.Circle.GaussianExponentialSampleMatrix

/-! # Recover the sample from rotated determinants

Conjugation reverses the common phase on the unit circle. One
multiplication by its original power therefore suffices for every
row, even when the sum vanishes. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalOrbitRows (orbit_entry_unit)
open GaussianBalancedRadiusSyntax (unit)
open GaussianMinorProjection (fits)
open GaussianRationalConjugation (point point_canonical point_congr point_mul)
open GaussianRationalDyadicOrbit (rotation rotation_unit)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qnormSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalOrbitMoments (circleRows sample sample_at tag gridData)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem undo_phase {z w u v : PTm n} (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one)
    (e : Γ ⊢[PRAAx] u ≐ qmul (power z w) v) :
    Γ ⊢[PRAAx] point v ≐ qmul (power z w) (point u) := by
  have p := (point_congr e).eqTrans (point_mul _ _)
  have cancel := (qmul_commutative _ _).eqTrans (unit_square z w hz)
  exact ((qmul_congr (.eqRefl (power z w)) p).eqTrans ((qmul_associative _ _ _).eqSymm.eqTrans
    ((qmul_congr cancel (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans
      (qmul_one_right _ (point_canonical v)))))).eqSymm

theorem rotated_sample (d : Data) (i j x K N k l : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x)
    (hj : Γ ⊢[PRAAx] lt j (unit (succ k))) :
    let z := entry (circleRows k l) j
    let y := gridData (degreeSum d x) (width d x) K N x k l
    Γ ⊢[PRAAx] inst2 (sample (familyCode d)) i (inst2 tag j y) ≐
      qmul (power z (weightSum d x)) (point (rawSum d i x z K N)) := by
  intro z y
  have hz := (orbit_entry_unit (rotation k l) _ j hj (rotation_unit k l)).andE₂
  exact (sample_at _ _ _ _ _ _ _ _ _ _).eqTrans (undo_phase hz (sum_rotation d i x z K N h))

#print axioms undo_phase
#print axioms rotated_sample

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
