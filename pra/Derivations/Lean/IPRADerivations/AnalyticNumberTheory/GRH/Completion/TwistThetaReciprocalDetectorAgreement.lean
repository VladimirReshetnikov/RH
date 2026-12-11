import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaReciprocalDetectorRows

/-! The native rounded comparison gives the literal finite quadrature
block agreement for the original detector segment and reflected tags. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEulerPositivePowerChartImageLattice (subst_start)
open GaussianPartitionedFiniteSumDistance (blockAgreement blockLength subst_blockLength)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocalLattice (cut data firstAddress timeIndex subst_data subst_sourceData subst_timeIndex subst_mesh)
open GaussianRationalReciprocalScaledPartition (scaledMesh)
open GaussianRationalRiemannRefinement (termsDistance subst_termsDistance)
open RationalGaussianRealPart (embedBody)
open TwistThetaAmplitudes (unitAmplitudes subst_unitAmplitudes)
open TwistThetaDetectorNormSegment (body packet)
open TwistThetaGaussianShiftIdentity (piBound)
open TwistThetaLeftMellinFineCells (thetaRadius)
open TwistThetaPanelSchedule (mesh precision slope)
open TwistThetaReciprocalDetectorClock (normClock padded_source_distance)
open TwistThetaReciprocalDetectorRows (sample tagBody tagData subst_tagData subst_packet fine_at tag_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst firstAddress [subst_sourceData, subst_start]
ipra_subst scaledMesh [subst_mesh]

set_option maxHeartbeats 800000 in
/-- At the exact detector scale and offset, the two literal row bodies
agree to 2/H throughout every reflected block. -/
theorem block_agreement (f : PTm 2) (P V A N K T R a S H prime k p q x z : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hV : Γ ⊢[PRAAx] le one V) (hA : Γ ⊢[PRAAx] le one A)
    (hK : Γ ⊢[PRAAx] le one K) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T) (hH : Γ ⊢[PRAAx] le one H)
    (floor : Γ ⊢[PRAAx] le (P*(A+N)) (T*V)) (ceiling : Γ ⊢[PRAAx] le V (num 16*(P*A)))
    (hk : Γ ⊢[PRAAx] le k one) (coef : Γ ⊢[PRAAx] unitAmplitudes f S x)
    (readMesh : Γ ⊢[PRAAx] scaledMesh P V A N (T*K) ≐ (T*K)*R)
    (readStart : Γ ⊢[PRAAx] firstAddress V A N (T*K) ≐ K*R+a)
    (meshPaid : Γ ⊢[PRAAx] le (mesh S (normClock T H) z*((num 16*num 16)*P)) V)
    (clockP : Γ ⊢[PRAAx] le (precision S (normClock T H)) p)
    (clockQ : Γ ⊢[PRAAx] le (precision S (normClock T H)) q) :
    Γ ⊢[PRAAx] blockAgreement cut (embedBody (body f)) (tagBody f) N (data V A N (T*K))
      (packet S prime K T R k p x z H a) (tagData P V A N S prime k q x z H) two H := by
  unfold blockAgreement
  ipra_enter [hi] with [hP, hV, hA, hK, hS, hT, hH, floor, ceiling, hk, coef, readMesh, readStart, meshPaid, clockP, clockQ]
    using [subst_termsDistance, subst_blockLength, subst_data, subst_tagData, subst_packet, subst_unitAmplitudes,
      subst_firstAddress, subst_scaledMesh, mesh, precision, slope, normClock, thetaRadius, piBound,
      GaussianNameBounds.subst_U]
  unfold termsDistance
  ipra_enter [hj] with [hi, hP, hV, hA, hK, hS, hT, hH, floor, ceiling, hk, coef, readMesh, readStart, meshPaid, clockP, clockQ]
    using [subst_blockLength, subst_data, subst_tagData, subst_packet, subst_unitAmplitudes, subst_inst2,
      subst_firstAddress, subst_scaledMesh, mesh, precision, slope, normClock, thetaRadius, piBound,
      GaussianNameBounds.subst_U]
  let sh (v : PTm n) := Syn.shift (Syn.shift v)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let J := sh T*sh K
  let d := data (sh V) (sh A) (sh N) J
  let Δ := lt j (blockLength cut i d) :: lt i (sh N) :: Γ.map (Fm.shift ∘ Fm.shift)
  let x' := packet (sh S) (sh prime) (sh K) (sh T) (sh R) (sh k) (sh p) (sh x) (sh z) (sh H) (sh a)
  let y' := tagData (sh P) (sh V) (sh A) (sh N) (sh S) (sh prime) (sh k) (sh q) (sh x) (sh z) (sh H)
  let b := timeIndex (sh A) (sh N) i
  let c := timeIndex (sh A) (sh N) (succ i)
  let X := firstAddress (sh V) (sh A) (sh N) J+ap2 cut i d+j
  let M := scaledMesh (sh P) (sh V) (sh A) (sh N) J
  have hcoarse : Δ ⊢[PRAAx] le (sh P*b) (sh T*sh V) :=
    le_trans (mul_le_mul_left (sh P) (add_le_add_left (sh A) (Common.monus_le_self (sh N) i))) floor
  have hfine : Δ ⊢[PRAAx] le (sh V) (num 16*(sh P*c)) :=
    le_trans ceiling (mul_le_mul_left (num 16) (mul_le_mul_left (sh P) (le_add_right (sh A) _)))
  have near := padded_source_distance f (sh P) (sh V) (sh A) (sh N) J i j (sh S) (sh T) (sh H)
    (sh prime) (sh k) (sh p) (sh q) (sh x) (sh z)
    hP hV hA (positive_product _ _ hT hK) hS hT hH hi (le_of_lt hj) hfine hcoarse hk coef meshPaid clockP clockQ
  have readTime : Δ ⊢[PRAAx] sh K*sh R+(sh a+(ap2 cut i d+j)) ≐ X :=
    (by ipra_ring : Δ ⊢[PRAAx] sh K*sh R+(sh a+(ap2 cut i d+j)) ≐ (sh K*sh R+sh a)+ap2 cut i d+j).eqTrans
      (congrAdd (congrAdd readStart.eqSymm (.eqRefl _)) (.eqRefl j))
  have readM : Δ ⊢[PRAAx] J*sh R ≐ M := readMesh.eqSymm
  have samePoint : Δ ⊢[PRAAx] sample f (sh S) (sh prime) (sh K*sh R+(sh a+(ap2 cut i d+j))) (J*sh R)
      (sh k) (sh p) (sh x) (sh z) (sh H) ≐ sample f (sh S) (sh prime) X M (sh k) (sh p) (sh x) (sh z) (sh H) := by
    ipra_congr (sample f (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl _, .eqRefl _, readTime, readM, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _]
      using [TwistThetaReciprocalDetectorRows.subst_sample]
  have left := (inst2_offB_pair (Γ := Δ) (embedBody (body f)) j (ap2 cut i d) x').eqTrans
    ((fine_at f (sh S) (sh prime) (sh K) (sh T) (sh R) (sh k) (sh p) (sh x) (sh z) (sh H)
      (sh a) (ap2 cut i d+j)).eqTrans samePoint)
  have right := tag_at (Γ := Δ) f (sh P) (sh V) (sh A) (sh N) (sh S) (sh prime) (sh k) (sh q) (sh x) (sh z) (sh H) i
  exact distance_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _) near

#print axioms block_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalDetectorAgreement
