import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalEulerReportBudget

/-! At any report mesh whose bit budget pays the chosen integer R, the
entire half-plane Re(s)≥1+1/R is certified on the original clocks at all
ordinates. The budget is independent of q, height, and the query fractions. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRateReport

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalMeshComparator (rawSample floorDenominator precision)
open PrincipalTaylorPrescribedBudget (prescribedStage activeShell suffixPrecision)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open RawCharacterPrunedSampling (inputPrecision shortCutoff)
open GaussianRootSchedule (binaryLength)
open PrincipalTaylorOuterRows (samplingClock)
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalLowerBounds (lower)
open GaussianRationalLowerWithError (lower_after_error)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalDyadicPoleCorrection (corrected_of_head)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor)
open RawCharacterCommonTaylorRow (meshPrecisionAtRadius observationClockAtRadius)
open RawCharacterRealWeightAgreement (comparisonBit)
open PrincipalEulerHeadFloor (denominator)
open PrincipalEulerReportBudget (stage scale bits denominator_positive)
open RawCharacterDyadicRate (gap)
open RetainedMobiusCutoffInverse (rootClock pays_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Independent root and prefix clocks are sufficient at this real-part
margin as soon as they pay the stated number of bits. -/
theorem raw_head (R M q K p a b tp tn den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (phase : Γ ⊢[PRAAx] le (bits R) p)
    (root : Γ ⊢[PRAAx] le (bits R) K) (span : Γ ⊢[PRAAx] le (PrincipalEulerReportBudget.length R) M) :
    Γ ⊢[PRAAx] lower (rawHead M q K p a b tp tn den) one (two*denominator R) := by
  let x := PrincipalEulerReportBudget.length R
  let K' := rootClock x K p a b tp tn den
  let A := denominator R
  let D := scale R
  let U := rawHead x q K' p a b tp tn den
  let V := rawHead x q K p a b tp tn den
  let W := rawHead M q K p a b tp tn den
  have ha := denominator_positive (Γ := Γ) R
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [ha] using [D, scale]
  have val := PrincipalEulerHeadFloor.head_floor q x K p a b tp tn den R hq (by ipra_pos) hb hd hr hg hp
    (le_trans (PrincipalEulerReportBudget.phase_bits R) phase) (PrincipalEulerReportBudget.rectangle R)
  have base : Γ ⊢[PRAAx] lower U ((two+one)+one) D :=
    lower_weaken _ _ _ _ _ hD ha (by ipra_le! using [D, scale]) val
  have changeClock :=
    PrincipalEulerRawHeadTransfer.clocks x q K K' p a b tp tn den hq hb hd (pays_floor _ _ _ _ _ _ _ _)
  have e := distance_radius_mono U V (x*num 3) (unit K) one D (by ipra_pos) hD
    (by ipra_le! with [PrincipalEulerReportBudget.root_bits R, unit_monotone root]
      using [PrincipalEulerReportBudget.clockCost, x, D]) changeClock
  have fixed := lower_after_error U V (two+one) one D (le_refl one) hD base e
  have tail := PrincipalWeightedDyadicRows.raw_tail q K p a b tp tn den R M (stage R) hq hp hb hg hd hr span
  have err := distance_radius_mono W V (two*(two*unit R)) (unit (stage R)) one D (by ipra_pos) hD
    (by ipra_le! with [PrincipalEulerReportBudget.raw_tail_budget R] using [D]) tail
  have paid := lower_after_error V W two one D (le_refl one) hD fixed (distance_symmetric _ _ _ _ hD err)
  exact lower_weaken _ one (two*A) two D (by ipra_pos [ha]) hD (by ipra_le! using [A, D, scale]) paid

/-- The full report query has its prescribed original floor whenever its
mesh exponent pays the positive rate R. -/
theorem scheduled_floor (q J L a b tp tn R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b)
    (budget : Γ ⊢[PRAAx] le (bits R+num 7) (meshExponent q J L)) :
    Γ ⊢[PRAAx] lower (rawSample q J L a b tp tn b) one (floorDenominator q J L) := by
  let E := meshExponent q J L
  let k := prescribedStage q J L
  let s := workingPrecision q J (precision q J L)
  let τ := activeShell q J s k
  let N := shortCutoff q τ
  let P := inputPrecision s N
  let B := binaryLength q+two*τ
  let K := samplingClock q J k B P b
  let X := PrincipalEulerReportBudget.length R
  let T := stage R
  let A := denominator R
  let D := two*A
  have hA := denominator_positive (Γ := Γ) R
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos [hA] using [D]
  have bs : Γ ⊢[PRAAx] le (bits R) E := by ipra_le! with [budget]
  have e7 : Γ ⊢[PRAAx] le (num 7) E := by ipra_le! with [budget]
  have es : Γ ⊢[PRAAx] le E s := by ipra_le! using [s, workingPrecision, precision]
  have ep : Γ ⊢[PRAAx] le E P := le_trans es (le_add_right _ _)
  let m := meshPrecisionAtRadius P B (anchor J)
  let o := observationClockAtRadius P B (anchor J) (termCountFor q J k)
  have pk : Γ ⊢[PRAAx] le P K := le_trans (le_trans (le_add_right _ _) (le_add_right m _))
    (le_trans (by ipra_le! with [mul_le_mul_left o hb] : Γ ⊢[PRAAx] le o (o*b))
      (le_trans (le_succ_self _) (le_add_right (comparisonBit o b) _)))
  have tax : Γ ⊢[PRAAx] le (T*R) E := le_trans (PrincipalEulerReportBudget.length_bits R) bs
  have stagePaid : Γ ⊢[PRAAx] le T E := by ipra_le! with [tax, mul_le_mul_left T hr]
  have ex : Γ ⊢[PRAAx] le (T*R) (two*τ) := by
    ipra_le! with [tax, es] using [τ, activeShell, suffixPrecision]
  have len : Γ ⊢[PRAAx] le X N := le_trans (unit_monotone ex)
    (le_congr (one_mul (unit (two*τ))) (.eqRefl _) (mul_le_mul_right (unit (two*τ)) hq))
  have head := raw_head R N q K P a b tp tn b hq hb hb hr hg (le_trans e7 ep)
    (le_trans bs ep) (le_trans bs (le_trans ep pk)) len
  have correct : Γ ⊢[PRAAx] le (num 4*(R*D)) (unit T) := PrincipalEulerReportBudget.correction_budget R
  have low := corrected_of_head N q J K P a b tp tn R T D hq (le_trans e7 ep) hb hr hg len hD correct head
  have ample : Γ ⊢[PRAAx] le (two*(R*D)) (floorDenominator q J L) :=
    le_trans (by ipra_le! with [correct] : Γ ⊢[PRAAx] le (two*(R*D)) (unit T))
      (unit_monotone (by ipra_le! with [stagePaid]))
  exact lower_weaken _ one (floorDenominator q J L) one (two*(R*D))
    (by ipra_pos using [floorDenominator]) (by ipra_pos [hr, hD]) (by ipra_le! with [ample]) low

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalEulerRateReport
