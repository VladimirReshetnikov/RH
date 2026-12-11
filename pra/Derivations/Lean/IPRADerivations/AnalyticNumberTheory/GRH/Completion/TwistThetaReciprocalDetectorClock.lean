import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalBlockVariation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWeightedNormDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorRootDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinFineCells

/-! One computable reciprocal block clock pays the literal Gaussian,
reciprocal-time, and rounded-root observation differences. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorClock

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianEuclideanDistanceName (fraction)
open GaussianPartitionedFiniteSumDistance (blockLength)
open GaussianRationalDistanceOrder (distance_radius_mono distance_radius_mono_den)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocalLattice (cut data firstAddress timeIndex lattice_positive)
open GaussianRationalReciprocalScaledPartition (scaledMesh)
open RationalArithmetic (add)
open RationalGaussianEmbedding (embed)
open TwistThetaAmplitudes (unitAmplitudes)
open TwistThetaDetectorRootDistance (padded_lower_distance)
open TwistThetaLeftMellinFineCells (thetaRadius)
open TwistThetaMarkedEnvelope (lower)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaPanelSchedule (mesh precision slope)
open TwistThetaReciprocalBlockVariation (source_distance)
open TwistThetaReciprocalCompactMesh (compact_block_coordinates)
open TwistThetaTailIntegrand (theta_bound)
open TwistThetaWeightedNormDistance (reciprocal_time_distance weighted_distance)
open TwistThetaWeightedNormVariation (weightedNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def normClock (T H : PTm n) : PTm n :=
  let A := thetaRadius T
  ((T*T)*(A*A)+T*((A+A)*num 3))*(H*H)

private theorem theta_radius_bound (f : PTm 2) (S r U V k p x z T : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f S x)
    (floor : Γ ⊢[PRAAx] le V (T*U)) :
    Γ ⊢[PRAAx] bounded (thetaSum f S r U V k p x z) (thetaRadius T) one :=
  bounded_radius_mono _ _ _ _ _ (positive_product U U hU hU) (le_refl one)
    (le_congr (by ipra_ring) (by unfold thetaRadius; ipra_ring)
      (mul_le_mul_left two (Common.mul_le_mul floor floor)))
    (theta_bound f S r U V k p x z hS hU hV hk coef)

/-- A reflected coarse tag and every fine node in its block have the
same padded detector sample up to the explicit 2/H rounding allowance. -/
theorem padded_source_distance (f : PTm 2) (P V A N R i j S T H prime k p q x z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hR : Γ ⊢[PRAAx] le one R) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j (blockLength cut i (data V A N R)))
    (inside : Γ ⊢[PRAAx] le V (num 16*(P*timeIndex A N (succ i))))
    (floor : Γ ⊢[PRAAx] le (P*timeIndex A N i) (T*V))
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f S x) :
    let E := normClock T H
    (Γ ⊢[PRAAx] le (mesh S E z*((num 16*num 16)*P)) V) →
    (Γ ⊢[PRAAx] le (precision S E) p) → (Γ ⊢[PRAAx] le (precision S E) q) →
    let M := scaledMesh P V A N R
    let X := firstAddress V A N R+ap2 cut i (data V A N R)+j
    let B := P*timeIndex A N i
    let fine := thetaSum f S (succ prime) X M k p x z
    let coarse := thetaSum f S (succ prime) V B k q x z
    (Γ ⊢[PRAAx] distanceBounded (embed (add (lower fine M X H) (fraction two H)))
      (embed (add (lower coarse B V H) (fraction two H))) two H) := by
  intro E meshPaid clockP clockQ M X B fine coarse
  let W := j*B
  let K := mesh S E z
  let D := thetaRadius T
  have hB : Γ ⊢[PRAAx] le one B := positive_product P _ hP (le_trans hA (le_add_right A _))
  have hM : Γ ⊢[PRAAx] le one M := positive_product P _ hP (lattice_positive V A N R hR)
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hT] using [D, thetaRadius]
  have hE : Γ ⊢[PRAAx] le one E := by ipra_pos with [hT, hH, hD] using [E, normClock]
  have hSlope : Γ ⊢[PRAAx] le one (slope S z) := by ipra_pos with [hS] using [slope]
  have hEK : Γ ⊢[PRAAx] le E K := by ipra_le! with [hSlope] using [K, mesh]
  have hK := le_trans hE hEK
  ipra_rcases (compact_block_coordinates P V A N R i j (num 16) K hP hV hA hR hK hi hj inside meshPaid)
    as ⟨gap, pay, _⟩
  have increasing : Γ ⊢[PRAAx] le (V*M) (X*B) := le_of_eq_add gap.eqSymm
  have left : Γ ⊢[PRAAx] le (B*M) (T*(V*M)) :=
    le_congr (.eqRefl (B*M)) (by ipra_ring) (mul_le_mul_right M floor)
  have right : Γ ⊢[PRAAx] le (T*(V*M)) (B*(T*X)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left T increasing)
  have fineFloor : Γ ⊢[PRAAx] le M (T*X) := Common.mul_cancel_le hB (le_trans left right)
  have hX := Common.one_le_of_pos (DiophantineNumberTheory.Coprime.pos_of_eq_mul
    (Common.pos_of_one_le (le_trans hM fineFloor)) (.eqRefl (T*X)))
  have radiusFine := theta_radius_bound f S (succ prime) X M k p x z T hS hX hM hk coef fineFloor
  have radiusCoarse := theta_radius_bound f S (succ prime) V B k q x z T hS hV hB hk coef floor
  have thetaNear := source_distance f P V A N R i j S E prime k p q x z hP hV hA hR hE hS hi hj
    inside meshPaid clockP clockQ hk coef
  have timeNear := distance_radius_mono_den hE hEK (reciprocal_time_distance V B X M W T K hV hX hK
    (.andI floor fineFloor) gap pay)
  have weighted := weighted_distance fine coarse V B X M D D T (num 3) E (T*T) E hV hX hE hE
    floor radiusFine radiusCoarse thetaNear timeNear
  have paid : Γ ⊢[PRAAx] le (((T*T)*E*(D*D)+T*((D+D)*num 3*E))*(H*H)) (one*(E*E)) := by
    exact le_congr (by dsimp only [E, D, normClock]; ipra_ring)
      (by ipra_ring) (le_refl (E*E))
  have near := distance_radius_mono _ _ _ _ one (H*H) (positive_product E E hE hE)
    (positive_product H H hH hH) paid weighted
  exact padded_lower_distance fine coarse V B X M H hV hX hH near

#print axioms padded_source_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorClock
