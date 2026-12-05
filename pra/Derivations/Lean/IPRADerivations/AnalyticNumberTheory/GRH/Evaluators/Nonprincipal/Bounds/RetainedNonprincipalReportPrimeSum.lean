import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.RetainedNonprincipalReportAverageAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Averages.RetainedPerronPrimeAverageError
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedReportEulerSideBudget

/-! Read the literal prime sum on the common marked nonprincipal report. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative)
open GaussianRationalReciprocal (bounded_negative)
open GaussianReconstructionRoots (distance_triangle norm_from_distance)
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
  have hL := positive_product _ _ (Common.one_le_succ (Γ := Γ) (num 15))
    (positive_product _ _ (unit_positive k) (weight_denominator_positive (reportJT q y)))
  have hN : Γ ⊢[PRAAx] le one (sideDenominator k q y) :=
    positive_product _ _ (Common.one_le_succ (num 5))
      (positive_product _ _ (Common.one_le_succ (num 7)) hL)
  exact positive_product _ _ (Common.one_le_succ (num 63))
    (positive_product _ _ (positive_product _ _ (unit_positive (succ v)) hD) hN)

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
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 63))
    (positive_product _ _ (report_smoothing_guards y hy).andE₁ (report_height_positive q y))
  have hden : Γ ⊢[PRAAx] le one d := paid_report_prime_error_denominator_positive k v y q D hD
  have split : Γ ⊢[PRAAx] d₀ ≐ d*B := by dsimp only [d₀,d,F₀,F]; ipra_ring
  have hden₀ : Γ ⊢[PRAAx] le one d₀ :=
    le_congr (.eqRefl _) split.eqSymm (positive_product _ _ hden hB)
  have small : Γ ⊢[PRAAx] le E₀ (E*B) :=
    le_congr (by dsimp only [E₀]; ipra_ring) (by dsimp only [E]; ipra_ring)
      (add_le_add_left (num 3*B*D+Q*B) (mul_le_mul_right (Q*D) hV))
  have paid : Γ ⊢[PRAAx] le a₀ (a*B) :=
    le_congr (by dsimp only [a₀,F₀]; ipra_ring) (by dsimp only [a,F]; ipra_ring)
      (add_le_add_left (A*((Q*B*D)*N)+M*(Q*B*D)*num 64) (mul_le_mul_right (N*num 64) small))
  have cross : Γ ⊢[PRAAx] le (a₀*d) (a*d₀) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] (a*B)*d ≐ a*(d*B)).eqTrans
      (congrMul (.eqRefl _) split.eqSymm)) (mul_le_mul_right d paid)
  exact distance_radius_mono _ _ _ _ _ _ hden₀ hden cross
    (computed_report_prime_sum_against_residues k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv)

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
  exact norm_from_distance _ _ _ _ _ _ (paid_report_prime_error_denominator_positive k v y q D hD) hB
    (computed_report_prime_sum_against_residues_paid k v n₀ y q o H D z hn₀ hy hyn hq ho hWin hH hD hv)
    (bounded_negative R A B hB bound)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedNonprincipalReportPrimeSum
