import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartZero

/-! Multiplying the native gauge by the sigma phase moves its real
coordinate by the half-period. This equality uses the same vertical
coordinate in both radial factors. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaShiftGauge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianNameArithmetic (multiplyData multiplyF multiply_fast multiplyModulus product_distance)
open GaussianNameBounds (U sample_bound)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope multiply_sample_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_congr distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (gF gData)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection radialCorrection)
open TerminalVacuumJacobiGaugeNormalized (gaugeCap gauge_bound)
open TerminalVacuumJacobiGaugeSamples (gauge rotation denominator_positive)
open TerminalVacuumJacobiNamedPhaseAdd (data name subst_data)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex subst_halfAddress subst_gaugeIndex)
open TerminalVacuumJacobiSummand (phaseOrder order_positive subst_phaseOrder)
open TerminalVacuumSignedPhaseAdd (phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twist (N : PTm n) (b : ZT n) := data (phaseOrder N) (gaugeIndex N b)
def budget (N d H : PTm n) (a b : ZT n) :=
  let R := TerminalVacuumJacobiGaugeName.budget d H
  (multiplyModulus gF nameF (gData N d H a b) (twist N b)+one)+
    (R*U nameF (twist N b)+gaugeCap*productBudget)+two*TerminalVacuumSignedPhaseAdd.budget+R

ipra_subst twist
ipra_subst budget [gData,gaugeCap,pw,productBudget]

theorem shifted_index (B : PTm n) (a b : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (-phaseCorrection a b+gaugeIndex (two*B) b)
      (-phaseCorrection (halfAddress B a) b) := by
  ipra_lc [halfAddress,phaseCorrection,gaugeIndex]

private theorem shift_sample (B d H j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one (two*B)) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    let p := phasePrecisionFloor j
    let G := gauge p j N (numerator d j) (denominator j) H
    Γ ⊢[PRAAx] distanceBounded (qmul (G a b) (rotation p N (gaugeIndex N b)))
      (G (halfAddress B a) b) (two*TerminalVacuumSignedPhaseAdd.budget) (unit j) := by
  intro N p G
  let P := phaseOrder N
  let i := -phaseCorrection a b
  let k := gaugeIndex N b
  let l := -phaseCorrection (halfAddress B a) b
  let D := TerminalVacuumJacobiGaugeSamples.denominator N (denominator j)
  let q := GaussianEulerDecayMesh.observation (numerator d j*radialCorrection H b) D j
  have hp := order_positive N hN
  have he := denominator_positive N (denominator j) hN (coefficient_range d j hd).andE₁
  have seam : Γ ⊢[PRAAx] ZT.eq (i+k-l) (ZT.ofNat P*ZT.ofNat zero) := by
    ipra_lc [i,k,l,N,phaseCorrection,halfAddress,gaugeIndex]
  have phase := phase_product p P j i k hp (le_refl _)
  have d₁ := distance_mul_left_one (unit_positive j)
    (observation_bound j (numerator d j*radialCorrection H b) D he) phase
  exact distance_congr (qmul_associative q _ _).eqSymm
    (qmul_congr (.eqRefl _) (phase_congr p P (i+k) l _ hp seam)) (.eqRefl _) (.eqRefl _) d₁

private theorem at_precision (B d H j : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one (two*B)) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] distanceBounded
      (ap2 (multiplyF gF nameF) j (multiplyData gF nameF (gData N d H a b) (twist N b)))
      (ap2 gF j (gData N d H (halfAddress B a) b)) (budget N d H a b) (unit j) := by
  intro N
  let P := phaseOrder N
  let p := phasePrecisionFloor j
  have hp := order_positive N hN
  have hE := unit_positive (Γ := Γ) j
  have ht := name P (gaugeIndex N b) hp
  have close := TerminalVacuumJacobiPhaseName.against_name p P (remainder (gaugeIndex N b) P) j j
    hp (le_of_lt (remainder_range _ _ hp)) (le_refl _) (le_refl _)
  have near (c : ZT n) := TerminalVacuumJacobiGaugeName.against_name p j j N d H j j c b hN hd
    (le_refl j) (le_refl j) (le_refl p) (le_refl j)
  have change := product_distance _ _ _ _ _ _ _ _ _ hE (distance_symmetric _ _ _ _ hE (near a))
    (distance_symmetric _ _ _ _ hE close) (sample_bound nameF (twist N b) j ht)
    (gauge_bound p j N (numerator d j) (denominator j) H a b hN (coefficient_range d j hd).andE₁)
  have stage := multiply_sample_error gF nameF (gData N d H a b) (twist N b) j
    (TerminalVacuumJacobiGaugeName.point_name N d H a b hN hd) ht
  exact distance_triangle_same _ _ _ _ _ _ hE
    (distance_triangle_same _ _ _ _ _ _ hE (distance_triangle_same _ _ _ _ _ _ hE stage change)
      (shift_sample B d H j a b hN hd)) (near (halfAddress B a))

theorem shifted_gauge (B d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one (two*B)) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    let N := two*B
    Γ ⊢[PRAAx] crossEquivalent (multiplyF gF nameF) gF
      (multiplyData gF nameF (gData N d H a b) (twist N b)) (gData N d H (halfAddress B a) b) := by
  intro N
  have hG (c : ZT n) := TerminalVacuumJacobiGaugeName.point_name N d H c b hN hd
  have ht := name (phaseOrder N) (gaugeIndex N b) (order_positive N hN)
  refine equivalent_of_envelope _ _ _ _ (budget N d H a b)
    (multiply_fast _ _ _ _ (hG a) ht) (hG (halfAddress B a)) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd] using [N,subst_budget,subst_twist,gData,subst_halfAddress]
  ipra_scope j sh Δ shifting [B,d,H]
  exact at_precision B' d' H' j (a.subst (fun i => var i.succ)) (b.subst (fun i => var i.succ)) hN hd

#print axioms shifted_index
#print axioms shifted_gauge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaShiftGauge
