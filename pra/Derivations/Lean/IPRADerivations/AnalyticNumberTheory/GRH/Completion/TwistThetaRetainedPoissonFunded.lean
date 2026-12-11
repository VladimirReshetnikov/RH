import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedModeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPoissonInterval

/-! Assemble the pointwise retained Poisson witness from a fixed
spatial head and the pure Fourier schedule for the actual parity. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonFunded

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (point point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same distance_triangle_same)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalNormSquareTransport (value)
open GaussianRationalReciprocal (qone_bounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open RetainedCharacterDyadicRadius (phaseClock)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces)
open TwistThetaBilateralDualPrefix (bilateralPrefix negativePrefix centralTerm)
open TwistThetaDualFourierPrefix (dualPrefix subst_frequencyData)
open TwistThetaFiniteFourierFubini (subst_data)
open TwistThetaGaussFrequency (frequencySum)
open TwistThetaOriginalCoefficients (subst_originalData)
open TwistThetaCharacterAmplitudes (rawCharacterBody)
open TwistThetaCoefficientPhaseTransfer (nativeData)
open TwistThetaGaussUnitEnergy (gaussSum sampleRadius)
open TwistThetaNativeClassParity (reflectionBudget)
open TwistThetaNativeParitySign (parityBit)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaOriginalTruncation (thetaSum)
open TwistThetaRetainedGaussClock (energyBits rotated_energy)
open TwistThetaRetainedPhaseFunding (phaseBits phase_funds characterFloor character_funds)
open TwistThetaRetainedPoissonAssembly (modulation compared)
open TwistThetaRetainedPoissonInterval (atTime at_time_of_sample sample)
open TwistThetaRetainedResidueSum (weightedSum)
open TwistThetaRetainedSpatialFunding (parity modelBody modelData observationFloor)
open TwistThetaRetainedSpatialPrefix (residueSum residue_sum_double_theta)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst frequencySum [TwistThetaGaussPermutation.data]
ipra_subst dualPrefix [subst_frequencyData, subst_originalData]
ipra_subst negativePrefix [subst_data, subst_originalData]
ipra_subst centralTerm [TwistThetaGaussianParityVariation.subst_sample, subst_frequencySum]
ipra_subst bilateralPrefix [subst_centralTerm, subst_dualPrefix, subst_negativePrefix,
  TwistThetaNativeParitySign.subst_paritySign]

private theorem bilateral_parity (a b d c l F U V p z : PTm n) {j k : PTm n}
    (same : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] bilateralPrefix a b d c l F U V j p z ≐ bilateralPrefix a b d c l F U V k p z := by
  ipra_congr (bilateralPrefix (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
    (var 6) (var 7) (var 8) (var 9) (var 10) : PTm 11)
    with [.eqRefl a, .eqRefl b, .eqRefl d, .eqRefl c, .eqRefl l, .eqRefl F, .eqRefl U, .eqRefl V,
      same, .eqRefl p, .eqRefl z] using [subst_bilateralPrefix]


def modeCost (P : PTm n) : PTm n := P*(sampleRadius*(P*num 15))

def bits (P D : PTm n) : PTm n := binaryLength ((modeCost P+num 5)*D)

def rotation (odd : Bool) : PTm n := if odd then point true one one else qone

theorem rotation_guards (odd : Bool) :
    Γ ⊢[PRAAx] bounded (rotation odd) one one ⋏ value (rotation odd) ≐ qone := by
  cases odd
  · have real := GaussianRationalConjugation.point_one (Γ := Γ) (n := n)
    have prod := GaussianRationalSyntheticDivision.qmul_congr (.eqRefl qone) real
    exact .andI qone_bounded
      (prod.eqTrans (GaussianReciprocalHorner.qmul_one_right qone GaussianRationalSyntheticDivision.qone_canonical))
  · exact .andI (point_bound true one one one one (le_refl one) (le_refl one) (le_refl (one*one)))
      (TwistThetaOrdinaryGaussClock.quarter_turn_energy true)

def modes (odd : Bool) (p h P K l F U V z t : PTm n) : Fm PTm n :=
  let c := numeratorSquare h P U
  let d := denominatorSquare h V
  if odd then TwistThetaOrdinaryResidueComparison.comparisons p c d P K l F U V p z (num 15) (unit t)
  else TwistThetaEvenCofinalRows.comparisons p c d P K l F U V p z (num 14) (unit t)

theorem at_time_of_modes (odd : Bool) (Q o s₀ d N S p q U V D z K F h m l : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hd : Γ ⊢[PRAAx] Primes.prime d) (hodd : Γ ⊢[PRAAx] par d ≐ one) (hr : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one)
    (matchParity : Γ ⊢[PRAAx] parityBit (conductor Q o) (primitiveOrdinal Q o) ≐ parity odd)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (time : Γ ⊢[PRAAx] le U V)
    (hD : Γ ⊢[PRAAx] le one D) (hK : Γ ⊢[PRAAx] le one K)
    (low : Γ ⊢[PRAAx] le N ((conductor Q o*d)*K)) (high : Γ ⊢[PRAAx] le S F)
    (hp : Γ ⊢[PRAAx] le p m) (hq : Γ ⊢[PRAAx] le q m) :
    let a := conductor Q o
    let P := a*d
    let t := bits P D
    let s := phaseBits a d K F t D
    let R := observationFloor P K U (unit t) z
    (Γ ⊢[PRAAx] le V (num 16*(P*U))) →
    (Γ ⊢[PRAAx] le R h) → (Γ ⊢[PRAAx] le R m) →
    (Γ ⊢[PRAAx] le (phasePrecisionFloor s) l) →
    (Γ ⊢[PRAAx] modes odd m h P K l F U V z t) →
    (Γ ⊢[PRAAx] atTime Q o s₀ d P U V D z N S p q) := by
  intro a P t s R back root observe phase pure
  let b := primitiveOrdinal Q o
  let f := phaseClock (succ s₀)
  let c := characterFloor a s f
  let j := parityBit a b
  let g : PTm n := rotation odd
  let G := qmul g (gaussSum a b d c l)
  let w := weightedSum (modelBody odd) a b d c (modelData odd m h P K U V)
  let X := thetaSum rawCharacterBody (P*K) d U V j m (nativeData Q o c s) z
  have ha := (selected_induces Q o hQ ho).andE₁
  have hb := (selected_induces Q o hQ ho).andE₂.andE₂.andE₁
  have posA := Common.pos_of_one_le ha
  have hP := positive_product _ _ ha (le_trans Common.one_le_two hd.andE₁)
  have hPU := positive_product _ _ hP hU
  have hT := unit_positive (Γ := Γ) t
  ipra_rcases character_funds a s f as ⟨late,hc,half⟩
  ipra_rcases phase_funds a d K F t D as ⟨energyClock,sep,spatialPhase,dualPhase⟩
  have rootPhase : Γ ⊢[PRAAx] le (phasePrecisionFloor (energyBits a d D)) (phasePrecisionFloor s) :=
    add_le_add_right (num 526) energyClock
  have ggu := rotation_guards (Γ := Γ) (n := n) odd
  have gauss := (rotated_energy Q o d c l D g hQ ho hd hodd cop hD ggu.andE₂)
    (le_trans rootPhase hc) (le_trans rootPhase phase)
  have rawSpatial := TwistThetaRetainedSpatialFunding.funded odd a b d c m h h K U V z (unit t)
    posA hb matchParity hP hK hV time hT root root observe
  have halfLattice := residue_sum_double_theta a b d c U V m z s K posA hb hd hr hc half hV
  have snapped : Γ ⊢[PRAAx] distanceBounded (residueSum a b d c U V m z K) (qadd X X) one (unit t) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive s) hT
      (le_congr (.eqRefl _) (one_mul _).eqSymm spatialPhase) halfLattice
  have total := (binary_length_correct (Γ := Γ) ((modeCost P+num 5)*D)).andE₁
  have spatial : Γ ⊢[PRAAx] distanceBounded w (qadd X X) one D := by
    refine distance_radius_mono _ _ _ _ _ _ hT hD ?_
      (distance_triangle_same _ _ _ _ _ _ hT rawSpatial snapped)
    have base : Γ ⊢[PRAAx] le (num 3+one) (modeCost P+num 5) :=
      le_trans (by ipra_le!) (le_add_left (num 5) (modeCost P))
    exact le_congr (.eqRefl _) (one_mul (unit t)).eqSymm (le_trans (mul_le_mul_right D base) total)
  have paid : Γ ⊢[PRAAx] le ((modeCost P+one)*D) (unit t) := by
    exact le_trans (mul_le_mul_right D (add_le_add_left (modeCost P) (by ipra_le!))) total
  have modesPaid : Γ ⊢[PRAAx] distanceBounded w
      (qmul (modulation g P U V) (TwistThetaBilateralDualPrefix.bilateralPrefix a b d c l F V (P*U) j m z))
      (modeCost P) (unit t) := by
    cases odd
    · have bit : Γ ⊢[PRAAx] zero ≐ j := matchParity.eqSymm
      have near := (TwistThetaRetainedModeComparison.even a b d c m h K l F U V m z (num 14) (unit t)
        posA hb hPU hT) pure
      have phaseRead : Γ ⊢[PRAAx] TwistThetaBilateralDualPrefix.bilateralPrefix a b d c l F V (P*U) zero m z ≐
          TwistThetaBilateralDualPrefix.bilateralPrefix a b d c l F V (P*U) j m z :=
        bilateral_parity a b d c l F V (P*U) m z bit
      refine distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) phaseRead)
        (.eqRefl _) (.eqRefl _) ?_
      refine distance_radius_mono_same hT ?_ near
      have size : Γ ⊢[PRAAx] le (num 14) (P*num 15) :=
        le_trans (by ipra_le!) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (num 15) hP))
      exact mul_le_mul_left P (mul_le_mul_left sampleRadius size)
    · have bit : Γ ⊢[PRAAx] one ≐ j := matchParity.eqSymm
      have near := (TwistThetaRetainedModeComparison.odd a b d c m h K l F U V m z (num 15) (unit t)
        posA hb hPU hV time hT) pure
      have phaseRead : Γ ⊢[PRAAx] TwistThetaBilateralDualPrefix.bilateralPrefix a b d c l F V (P*U) one m z ≐
          TwistThetaBilateralDualPrefix.bilateralPrefix a b d c l F V (P*U) j m z :=
        bilateral_parity a b d c l F V (P*U) m z bit
      exact distance_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) phaseRead)
        (.eqRefl _) (.eqRefl _) near
  have close := (compared Q o d c l (P*K) F U V m m z s t (modeCost P) D g w
    hQ ho hd hr cop hU hD back ggu.andE₁ sep hc half dualPhase paid) spatial modesPaid
  exact at_time_of_sample Q o s₀ d P U V D z N S p q (P*K) F m m c s G
    (.andI low (.andI high (.andI hp (.andI hq (.andI late (.andI close gauss))))))

#print axioms at_time_of_modes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoissonFunded
