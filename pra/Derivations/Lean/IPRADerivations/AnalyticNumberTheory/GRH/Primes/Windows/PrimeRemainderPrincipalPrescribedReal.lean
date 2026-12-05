import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPoleCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalPrescribedCofinalComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalWeightedDyadicRows

/-! Compare actual regularized principal report values at variable real
arguments with an independently chosen fixed-gap raw cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrescribedReal

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (source_value)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianDyadicRowTail (cutoff)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (positive_product qmul qmul_canonical qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalLinearProduct (qadd_zero_right)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open PrimeRemainderPrincipalLogDerivative (reportStage reportLength report_length_large)
open PrimeRemainderPrincipalPoleCorrection (boundary_at_rate corrected_prefix_at_real_point)
open PrimeRemainderPrincipalRealDerivative (real_query)
open PrimeRemainderPrincipalRealLogDerivative (value)
open PrincipalPrescribedCofinalComparison
  (against_prescribed cost length phaseFloor weightFloor)
open PrincipalTaylorActiveAgreement (quarter_numerator)
open PrincipalTaylorActiveRadius (centered_vertex_quarter_gap_extended)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPoleCorrection (boundaryValue)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorSharedObservation (rawCorrected)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_at_least_1024)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterDyadicRate (gap)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedWideVertexAgreement (vertex_ordinate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem guards (J a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] le b a)
    (h4 : Γ ⊢[PRAAx] le a (num 4*b)) :
    Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient zero zero b) (anchor J) one ⋏
      bounded (coordinate a b zero zero b) (anchor J) one ⋏
      bounded (centeredQuery J a b zero zero b)
        (NonprincipalTaylorWideWeight.radiusNumeratorAt 3 (succ (succ (RetainedTaylorWideCutoffTail.reducedAnchor J)))) (num 4) := by
  have hA := anchor_at_least_1024 (Γ := Γ) J
  have h4A : Γ ⊢[PRAAx] le (num 4) (anchor J) := le_trans (le_of_eq_add (d := num 1020) (by ipra_ring)) hA
  have eq : Γ ⊢[PRAAx] ComplexPhase.coefficient zero (b*zero) b ≐ ComplexPhase.coefficient zero zero b := by
    ipra_congr (ComplexPhase.coefficient (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl zero,(by ipra_ring),.eqRefl b] using [ComplexPhase.subst_coefficient]
  have phase : Γ ⊢[PRAAx] bounded (ComplexPhase.coefficient zero zero b) zero one :=
    bound_congr eq (.eqRefl _) (.eqRefl _) (vertex_ordinate_bound b zero zero hb (zero_le _))
  have can := GaussianRationalHorner.ofGaussian_canonical (Γ := Γ) (ComplexPhase.numerator zero zero) b hb
  have imag := bound_congr (GaussianDeterminantSignTransport.negative_involution (ordinate zero zero b) can)
    (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (radiusPoint a b) (num 4) one :=
    bounded_radius_mono _ _ _ _ _ hb (le_refl _) (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) h4) (radius_bounded a b hb)
  have coord : Γ ⊢[PRAAx] bounded (coordinate a b zero zero b) (anchor J) one :=
    bounded_radius_mono_one (le_congr (add_zero _).eqSymm (.eqRefl _) h4A) (bounded_sum_one real imag)
  have half : Γ ⊢[PRAAx] le b (two*a) :=
    le_trans ha (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a Common.one_le_two))
  have hV := centered_vertex_quarter_gap_extended J b zero a zero hb half h4 (zero_le _) (zero_le _)
  have inner := bound_congr (real_query J b a hb).eqSymm (quarter_numerator J) (.eqRefl _) hV
  exact .andI (bounded_radius_mono_one (zero_le _) phase) (.andI coord inner)

/-- The literal corrected raw observation compares with the original
prescribed principal report at a variable real query. -/
theorem prescribed_real_value (q J u steps K p b g : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (h4 : Γ ⊢[PRAAx] le (b+g) (num 4*b))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (reportLength u) steps (b+g) b zero zero b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (reportLength u) p b) K) :
    let L := reportLength u
    let z := centeredQuery J (b+g) b zero zero b
    Γ ⊢[PRAAx] distanceBounded (rawCorrected (length q J L steps) q K p (b+g) b zero zero b (anchor J) z)
      (value q J (reportStage q J u) (b+g) b) (cost q J) (unit (prescribedStage q J L)) := by
  intro L z
  have ha : Γ ⊢[PRAAx] le b (b+g) := le_add_right _ _
  have admits := guards J (b+g) b hb ha h4
  have d := against_prescribed q J L steps K p (b+g) b zero zero b hq (report_length_large u) hb hb ha
    admits.andE₁ admits.andE₂.andE₁ admits.andE₂.andE₂ hp hK
  have read := (source_value q J L z).eqSymm.eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl _) (real_query J b (b+g) hb))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) d

def tailCost (R : PTm n) : PTm n := num 3*(two*(two*unit R))+two

/-- At any sufficiently late original raw witness prefix, change to a
fixed-gap cutoff and remove the small boundary correction. -/
theorem corrected_against_raw_product (q J K p b g R N t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (h4 : Γ ⊢[PRAAx] le (b+g) (num 4*b)) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R (b+g) b)
    (hN : Γ ⊢[PRAAx] le (cutoff R t) N) :
    Γ ⊢[PRAAx] distanceBounded (rawCorrected N q K p (b+g) b zero zero b (anchor J) (centeredQuery J (b+g) b zero zero b))
      (qmul (radiusPoint g b) (rawHead (cutoff R t) q K p (b+g) b zero zero b)) (tailCost R) (unit t) := by
  let D := radiusPoint g b
  let X := cutoff R t
  let U := unit t
  let A := rawHead N q K p (b+g) b zero zero b
  let B := rawHead X q K p (b+g) b zero zero b
  let E := boundaryValue q N (ComplexQuarticVariation.weightedPhase K p (b+g) b zero zero b N)
  have ht := unit_positive (Γ := Γ) t
  have smallG : Γ ⊢[PRAAx] le g (num 3*b) :=
    le_of_add_le_add_right (c := b) (le_congr (add_comm b g) (by ipra_ring) h4)
  have hD : Γ ⊢[PRAAx] bounded D (num 3) one :=
    bounded_radius_mono _ _ _ _ _ hb (le_refl _) (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) smallG)
      (radius_bounded g b hb)
  have raw := PrincipalWeightedDyadicRows.raw_tail q K p (b+g) b zero zero b R N t hq hP hb hg hb hR hN
  have prod := distance_mul_left_one ht hD raw
  have boundary : Γ ⊢[PRAAx] distanceBounded E qzero two U :=
    (distance_zero_iff E two U ht).iffMpr (boundary_at_rate q K p (b+g) b zero zero b R N t hq hP hb hb hg hN)
  exact distance_congr (corrected_prefix_at_real_point q J N K p b g hb).eqSymm
    (qadd_zero_right (qmul D B) (qmul_canonical _ _)) (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ ht prod boundary)

/-- The prescribed principal report and the product of the exact
pole factor with a fixed-gap bare Dirichlet prefix compare directly. -/
theorem prescribed_against_raw_product (q J u steps K p b g R t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (h4 : Γ ⊢[PRAAx] le (b+g) (num 4*b)) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R (b+g) b)
    (hN : Γ ⊢[PRAAx] le (cutoff R t) (length q J (reportLength u) steps))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (reportLength u) steps (b+g) b zero zero b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (reportLength u) p b) K) :
    let U := unit (prescribedStage q J (reportLength u))
    let V := unit t
    Γ ⊢[PRAAx] distanceBounded (value q J (reportStage q J u) (b+g) b)
      (qmul (radiusPoint g b) (rawHead (cutoff R t) q K p (b+g) b zero zero b))
      (cost q J*V+tailCost R*U) (U*V) := by
  intro U V
  have a := prescribed_real_value q J u steps K p b g hq hb h4 hp hK
  have b' := corrected_against_raw_product q J K p b g R _ t hq hb h4 hP hR hg hN
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have hV : Γ ⊢[PRAAx] le one V := unit_positive _
  exact distance_triangle _ _ _ _ _ _ _ hU hV (distance_symmetric _ _ _ _ hU a) b'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalPrescribedReal
