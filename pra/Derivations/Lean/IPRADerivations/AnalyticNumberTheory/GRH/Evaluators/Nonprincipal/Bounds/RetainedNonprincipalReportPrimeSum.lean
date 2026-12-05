import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportAverageAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeAverageError

/-! Read the literal prime sum on the common marked nonprincipal report. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportJT)
open PrincipalTaylorPrescribedBudget (majorantBits)
open RetainedCrossedRootReportScale (report_smoothing_guards)
open RetainedLeftBinWeights (weightDenominator weight_denominator_positive)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftGeneratedReportBound (report_height_positive)
open RetainedLeftPowerAmplitude (ceilingNumerator)
open RetainedLeftWeightedScore (weightedChargeMass)
open RetainedNonprincipalReportAverageAlignment (reportContour computed_report_average_against_residues)
open RetainedPerronMixedPayments (coefficientCap cutoffSideBudget)
open RetainedPerronPrimeAverageError (sampled_average_against_literal_primes)
open RetainedPerronPrimeCutoff (sampledPrimeSum)
open RetainedSignedGaussianResidual (residues)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At either actual report cutoff, the sum over primes approximates the
negative crossed residues at the same observation, with the exact ramp and
proper-power cost added to the contour and Perron errors. -/
theorem computed_report_prime_sum_against_residues (k v n₀ y q o H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) :
    let h := reportHT y
    let J := reportJT q y
    let c := reportContour v n₀ y q o H D
    let s := c.observation
    let Q := unit (succ v)
    let B := num 64*(h*J)
    let V := coefficientCap s*(cutoffSideBudget (y+h)+cutoffSideBudget y)
    let E := (num 3*B+V*Q)*D+one*(Q*B)
    let F := (Q*B)*D
    let L := chargeDenominator*(unit k*weightDenominator J)
    let W := weightedChargeMass chargeBody J h q
    let M := num 6*L+(ceilingNumerator k y*(num 2301*(W+W)))*num 8
    let N := num 6*(num 8*L)
    let A := h*(num 65*binaryLength (y+h))+(succ (succ (isqrt y)*succ (binaryLength y)))*(num 65*binaryLength y)
    Γ ⊢[PRAAx] distanceBounded (sampledPrimeSum s y q o)
      (qnegative (residues c.rowClock y h q o c.splitHeight c.splitStage c.denominator
        c.leftNumerator c.heightNumerator))
      (A*(F*N)+(E*N+M*F)*num 64) (num 64*(F*N)) := by
  intro h J c s Q B V E F L W M N A
  have hh := (report_smoothing_guards y hy).andE₁
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hF : Γ ⊢[PRAAx] le one F :=
    positive_product _ _ (positive_product _ _ (unit_positive (succ v))
      (positive_product _ _ h64 (positive_product _ _ hh (report_height_positive q y)))) hD
  have hL : Γ ⊢[PRAAx] le one L := positive_product _ _ (Common.one_le_succ (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive J))
  have hN : Γ ⊢[PRAAx] le one N := positive_product _ _ (Common.one_le_succ (num 5))
    (positive_product _ _ (Common.one_le_succ (num 7)) hL)
  have unsmoothed := sampled_average_against_literal_primes s y h q o hq ho hh
  exact distance_triangle _ _ _ _ _ _ _ h64 (positive_product _ _ hF hN)
    (distance_symmetric _ _ _ _ h64 unsmoothed)
    (computed_report_average_against_residues k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum
