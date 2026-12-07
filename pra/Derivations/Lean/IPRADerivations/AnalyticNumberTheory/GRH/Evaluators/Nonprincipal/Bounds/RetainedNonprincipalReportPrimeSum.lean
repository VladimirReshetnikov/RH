import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportAverageAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeAverageError
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerSideBudget
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Read the literal prime sum on the common marked nonprincipal report. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalMetric (bounded distanceBounded qnegative)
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
open RetainedReportEulerSideBudget (perron_side_paid_at_report)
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
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_metric_pos
  have hFN : Γ ⊢[PRAAx] le one (F*N) := by
    ipra_metric_pos with [hh, report_height_positive q y, weight_denominator_positive J] using [chargeDenominator]
  exact distance_triangle _ _ _ _ _ _ _ h64 hFN
    (distance_symmetric _ _ _ _ h64 (sampled_average_against_literal_primes s y h q o hq ho hh))
    (computed_report_average_against_residues k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv)

private def primeRampError (y h : PTm n) : PTm n :=
  h*(num 65*binaryLength (y+h))+
    (succ (succ (isqrt y)*succ (binaryLength y)))*(num 65*binaryLength y)

private def sideDenominator (k q y : PTm n) : PTm n :=
  num 6*(num 8*(chargeDenominator*(unit k*weightDenominator (reportJT q y))))

/-- Numerator and denominator after paying the Perron side allowance by one. -/
def paidReportPrimeError (k v y q D : PTm n) : PTm n × PTm n :=
  let h := reportHT y
  let J := reportJT q y
  let Q := unit (succ v)
  let E := (num 3+Q)*D+Q
  let F := Q*D
  let L := chargeDenominator*(unit k*weightDenominator J)
  let W := weightedChargeMass chargeBody J h q
  let M := num 6*L+(ceilingNumerator k y*(num 2301*(W+W)))*num 8
  let N := sideDenominator k q y
  ⟨primeRampError y h*(F*N)+(E*N+M*F)*num 64, num 64*(F*N)⟩

theorem paid_report_prime_error_denominator_positive (k v y q D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) : Γ ⊢[PRAAx] le one (paidReportPrimeError k v y q D).2 := by
  ipra_metric_pos with [weight_denominator_positive (reportJT q y)]
    using [paidReportPrimeError, sideDenominator, chargeDenominator]

/-- On the original report band, the inverse-square Perron side cost is
at most one. Cancel its former denominator in the literal prime bound. -/
theorem computed_report_prime_sum_against_residues_paid (k v n₀ y q o H D z : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) :
    let c := reportContour v n₀ y q o H D
    let e := paidReportPrimeError k v y q D
    Γ ⊢[PRAAx] distanceBounded (sampledPrimeSum c.observation y q o)
      (qnegative (residues c.rowClock y (reportHT y) q o c.splitHeight c.splitStage c.denominator
        c.leftNumerator c.heightNumerator)) e.1 e.2 := by
  intro c e
  let h := reportHT y
  let J := reportJT q y
  let Q := unit (succ v)
  let B := num 64*(h*J)
  let V := coefficientCap c.observation*(cutoffSideBudget (y+h)+cutoffSideBudget y)
  let L := chargeDenominator*(unit k*weightDenominator J)
  let W := weightedChargeMass chargeBody J h q
  let N := sideDenominator k q y
  let M := num 6*L+(ceilingNumerator k y*(num 2301*(W+W)))*num 8
  let A := primeRampError y h
  let E := (num 3+Q)*D+Q
  let F := Q*D
  let E₀ := (num 3*B+V*Q)*D+one*(Q*B)
  let F₀ := (Q*B)*D
  let d := num 64*(F*N)
  let d₀ := num 64*(F₀*N)
  let a₀ := A*(F₀*N)+(E₀*N+M*F₀)*num 64
  let a := A*(F*N)+(E*N+M*F)*num 64
  have hV : Γ ⊢[PRAAx] le V B := perron_side_paid_at_report v q y H hy hq hv hH
  have split : Γ ⊢[PRAAx] d₀ ≐ d*B := by dsimp only [d₀, d, F₀, F]; ipra_ring
  have paid : Γ ⊢[PRAAx] le a₀ (a*B) := by dsimp only [a₀, a, E₀, E, F₀, F]; ipra_le! with [hV]
  have cross : Γ ⊢[PRAAx] le (a₀*d) (a*d₀) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] (a*B)*d ≐ a*(d*B)).eqTrans
      (congrMul (.eqRefl _) split.eqSymm)) (mul_le_mul_right d paid)
  have h0 : Γ ⊢[PRAAx] distanceBounded (sampledPrimeSum c.observation y q o)
      (qnegative (residues c.rowClock y h q o c.splitHeight c.splitStage c.denominator
        c.leftNumerator c.heightNumerator)) a₀ d₀ :=
    computed_report_prime_sum_against_residues k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv
  change Γ ⊢[PRAAx] distanceBounded _ _ a d
  ipra_radius_mono h0
    with [cross, (report_smoothing_guards y hy).andE₁, report_height_positive q y,
      weight_denominator_positive J]
    using [sideDenominator, chargeDenominator]

/-- A native norm bound on this crossed-residue fold gives the literal
prime-sum norm bound at the same report observation. -/
theorem computed_report_prime_sum_bound_of_residues (k v n₀ y q o H D z A B : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hWin : Γ ⊢[PRAAx] le (succ (reportJT q y)) H) (hH : Γ ⊢[PRAAx] le H (reportJT q y+num 8))
    (hD : Γ ⊢[PRAAx] le one D) (hB : Γ ⊢[PRAAx] le one B)
    (hv : Γ ⊢[PRAAx] le v (majorantBits q (reportJT q y))) :
    let c := reportContour v n₀ y q o H D
    let e := paidReportPrimeError k v y q D
    let R := residues c.rowClock y (reportHT y) q o c.splitHeight c.splitStage c.denominator
      c.leftNumerator c.heightNumerator
    (Γ ⊢[PRAAx] bounded R A B) →
    (Γ ⊢[PRAAx] bounded (sampledPrimeSum c.observation y q o) (e.1*B+A*e.2) (e.2*B)) := by
  intro c e R bound
  ipra_metric_chain
    [computed_report_prime_sum_against_residues_paid k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv, bound]
    with [paid_report_prime_error_denominator_positive k v y q D hD]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum
