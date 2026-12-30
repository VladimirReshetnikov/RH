import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMinorExponentialSample
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDirectSampleCover
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianConjugateIsometry

/-! # Compare a rotated sum before correcting its phase

The index of the comparison sample and the accuracy remain unchanged.
Apply the same conjugation and rotation to the proposed witness. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianExponentialPolynomialSum (tableData)
open GaussianRationalConjugation (point subst_point unit_reflection_norm unit_reflection_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (qnormSq)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalOrbitMoments (circleRows tag tag_at gridData)
open GaussianRationalReciprocal (power subst_power)
open RationalArgmin (rationalLE_congr)
open RationalColumnPeak (nearbySample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rawSample (d : Data) : PTm 2 :=
  let j := fstT (var 1)
  let s := sndT (var 1)
  let y := sndT (sndT s)
  rawSum d (var 0) (fstT s) (entry (sndT y) j) (fstT (fstT y)) (sndT (fstT y))

def reflected (d : Data) (V : PTm 2) : PTm 2 :=
  let j := fstT (var 1)
  let s := sndT (var 1)
  let z := entry (sndT (sndT (sndT s))) j
  qmul (power z (weightSum d (fstT s))) (point V)

theorem raw_sample_at (d : Data) (m r i j x K N k l : PTm n) :
    Γ ⊢[PRAAx] inst2 (rawSample d) i (inst2 tag j (gridData m r K N x k l)) ≐
      rawSum d i x (entry (circleRows k l) j) K N := by
  rw [tag_at]
  ipra_eval! [rawSample,gridData,tableData,subst_rawSum,subst_entry]

theorem reflected_at (d : Data) (V : PTm 2) (m r i j x K N k l : PTm n) :
    let y := inst2 tag j (gridData m r K N x k l)
    Γ ⊢[PRAAx] inst2 (reflected d V) i y ≐
      qmul (power (entry (circleRows k l) j) (weightSum d x)) (point (inst2 V i y)) := by
  intro y
  unfold y
  rw [tag_at]
  ipra_eval! [reflected,gridData,tableData,subst_qmul,subst_power,subst_weightSum,subst_entry,subst_point]

theorem reflect_comparison {Y m j i v w B T p u s : PTm n}
    (hp : Γ ⊢[PRAAx] qnormSq p ≐ fraction one one) (ht : Γ ⊢[PRAAx] le one T)
    (ev : Γ ⊢[PRAAx] u ≐ qmul p (point v)) (ew : Γ ⊢[PRAAx] s ≐ qmul p (point w))
    (h : Γ ⊢[PRAAx] nearbySample Y m j i v w B T) :
    Γ ⊢[PRAAx] nearbySample Y m j i u s B T := by
  have norm := (GaussianRationalProductWitness.qnormSq_congr ev).eqTrans (unit_reflection_norm p v hp)
  have dist := unit_reflection_distance p w v _ _ hp (Common.one_le_two_mul T ht) h.andE₂.andE₂
  exact .andI h.andE₁ (.andI (rationalLE_congr norm.eqSymm (.eqRefl _) h.andE₂.andE₁)
    (distance_congr ew.eqSymm ev.eqSymm (.eqRefl _) (.eqRefl _) dist))

#print axioms raw_sample_at
#print axioms reflected_at
#print axioms reflect_comparison

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
