import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalPrescribedReal

/-! Read any later original principal report value through an
independently chosen fixed-gap principal Dirichlet prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 675000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealValueAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianDyadicRowTail (cutoff)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_stage_late)
open PrimeRemainderPrincipalPrescribedReal (prescribed_against_raw_product tailCost)
open PrimeRemainderPrincipalRealLogDerivative (value values_at_later_stages)
open PrincipalPrescribedCofinalComparison (cost length phaseFloor weightFloor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open PrincipalTaylorStageAgreement (queryStage)
open RawCharacterDyadicRate (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def referenceIndex (r q J a : PTm n) : PTm n :=
  queryStage q J r a zero zero+(r+binaryLength (cost q J))

def witnessLength (r q J a : PTm n) : PTm n := reportLength (referenceIndex r q J a)

/-- The actual prescribed stage is later than the explicit independent
reference index. -/
private theorem reference_late (r q J a : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (referenceIndex r q J a) (prescribedStage q J (witnessLength r q J a)) := by
  let v := referenceIndex r q J a
  let L := witnessLength r q J a
  have h : Γ ⊢[PRAAx] le one (prescribedStage q J L) := le_trans Common.one_le_two (le_add_right two _)
  exact le_congr (.eqRefl _) (Common.pos_of_one_le h).eqSymm (report_stage_late q J v hq)

/-- Independent observation clocks connect any later original principal
report with the exact pole factor times a strict-right raw prefix. -/
theorem report_against_raw_product (r q J u steps K p b g R t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (h4 : Γ ⊢[PRAAx] le (b+g) (num 4*b)) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hR : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R (b+g) b)
    (hu : Γ ⊢[PRAAx] le (queryStage q J r (b+g) zero zero) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost R*unit r) (unit t))
    (hN : Γ ⊢[PRAAx] le (cutoff R t) (length q J (witnessLength r q J (b+g)) steps))
    (hp : Γ ⊢[PRAAx] le (phaseFloor q J (witnessLength r q J (b+g)) steps (b+g) b zero zero b) p)
    (hK : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength r q J (b+g)) p b) K) :
    Γ ⊢[PRAAx] distanceBounded (value q J (reportStage q J u) (b+g) b)
      (qmul (radiusPoint g b) (rawHead (cutoff R t) q K p (b+g) b zero zero b)) (num 4) (unit r) := by
  let a := b+g
  let v := referenceIndex r q J a
  let L := witnessLength r q J a
  let P := unit (prescribedStage q J L)
  let Q := unit t
  let U := unit r
  let C := cost q J
  have hP' : Γ ⊢[PRAAx] le one P := unit_positive _
  have hQ : Γ ⊢[PRAAx] le one Q := unit_positive t
  have hU : Γ ⊢[PRAAx] le one U := unit_positive r
  have kLate : Γ ⊢[PRAAx] le (queryStage q J r a zero zero) (reportStage q J u) :=
    le_trans hu (report_stage_late q J u hq)
  have lLate : Γ ⊢[PRAAx] le (queryStage q J r a zero zero) (reportStage q J v) :=
    le_trans (le_add_right _ _) (report_stage_late q J v hq)
  have agree := values_at_later_stages r q J a b (reportStage q J u) (reportStage q J v)
    hq hb (le_add_right _ _) h4 kLate lLate
  have raw := prescribed_against_raw_product q J v steps K p b g R t hq hb h4 hP hR hg hN hp hK
  have payC : Γ ⊢[PRAAx] le (C*U) P :=
    le_trans (le_congr (mul_comm _ _) (pw_add two r (binaryLength C)).eqSymm
      (mul_le_mul_left U (binary_length_correct C).andE₁))
      (unit_monotone (le_trans (le_add_left _ _) (reference_late r q J a hq)))
  have paid : Γ ⊢[PRAAx] le ((C*Q+tailCost R*P)*U) (two*(P*Q)) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.add_le_add (mul_le_mul_right Q payC) (mul_le_mul_left P hshell))
  have cut := distance_radius_mono _ _ _ _ two U (positive_product _ _ hP' hQ) hU paid raw
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU agree cut)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPrincipalRealValueAlignment
