import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronAnalyticPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronLogPayment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronReportArithmetic

/-! The literal nonprincipal report rows fit the harmonic comparator scale. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open ComparatorHarmonicProgressions (harmonicUnit)
open GaussianRootSchedule (binaryLength)
open GeneratedExponentTables (count)
open OneSidedReportScaleTerms (reportHT reportLT)
open PrimePowerCutoffTable (retainedCount)
open RetainedCharacterPerronAggregate (retainedRowBudget nonprincipalReportObservation)
open RetainedCharacterPerronAnalyticPayment (reportScale report_log_le)
open RetainedCharacterPerronLogPayment (retained_log_mesh_payment)
open RetainedCharacterPerronReportArithmetic (report_unsmoothing_scale nonprincipal_report_log_mesh)
open RetainedComparatorHarmonicCutoff (rowErrorNumerator rowErrorDenominator)
open RetainedComparatorHarmonicRetiming (comparator_harmonic_geometry)
open RetainedPrimePowerEulerName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem root_at_double {N y : PTm n} (hyN : Γ ⊢[PRAAx] le y (two*N)) :
    Γ ⊢[PRAAx] le (succ (isqrt y)) (two*succ (isqrt N)) := by
  let S := succ (isqrt N)
  have upper : Γ ⊢[PRAAx] le (succ N) (S*S) :=
    le_congr (.eqRefl _) (congrMul (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm)
      (lt_isqrt_succ_sq N)
  have above : Γ ⊢[PRAAx] lt y ((two*S)*(two*S)) := by
    have h := mul_le_mul_left two upper
    have step : Γ ⊢[PRAAx] le (succ y) (two*succ N) := by
      ipra_le sl hyN + sl (zero_le one)
    have last : Γ ⊢[PRAAx] le (two*(S*S)) ((two*S)*(two*S)) :=
      le_of_eq_add (d := two*(S*S)) (by ipra_ring)
    exact le_trans (le_trans step h) last
  refine .orE (lt_or_le (isqrt y) (two*S)) Prf.hyp0 ?_
  exact le_lt_absurd _ (le_trans (sq_le_sq Prf.hyp0) (isqrt_le y)) above.wk

/-- The exact active-row budget fits the cutoff scale before the common
factorial rescaling. -/
theorem report_retained_row_allowance (N v q y H X D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyN : Γ ⊢[PRAAx] le y (two*N))
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hcount : Γ ⊢[PRAAx] le (retainedCount y) D) :
    let s := nonprincipalReportObservation v q y H
    let E := rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] le (retainedRowBudget s y (reportHT y) X D) ((num 64*E)*(num 9*reportScale N)) := by
  let s := nonprincipalReportObservation v q y H
  let p := clock s
  let E := rowErrorDenominator p X D
  let h := reportHT y
  let b := binaryLength (y+h)
  let L := reportLT N
  let B := succ (blog (two*N))
  let S := reportScale N
  let R := succ (isqrt y)*(L*L)
  have width : Γ ⊢[PRAAx] le (h*b) (two*R) := report_unsmoothing_scale N y hy hyN
  have scaled : Γ ⊢[PRAAx] le R (two*S) :=
    le_congr (.eqRefl _) (by
      change _ ⊢[PRAAx] (two*succ (isqrt N))*(B*B) ≐ two*(succ (isqrt N)*(B*B))
      ipra_ring) (Common.mul_le_mul (root_at_double hyN) (sq_le_sq (report_log_le N hN)))
  have wide : Γ ⊢[PRAAx] le (h*(num 65*b)*E) (num 130*(R*E)) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 65*E) width)
  have widePay : Γ ⊢[PRAAx] le (h*(num 65*b)*E) ((num 64*E)*(num 3*R)) :=
    le_trans wide (le_of_eq_add (d := num 62*(R*E)) (by ipra_ring))
  have logMesh : Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh p) := nonprincipal_report_log_mesh v q y H hH
  have logs := mul_le_mul_right (num 64) (retained_log_mesh_payment p y X D logMesh hcount)
  have paid : Γ ⊢[PRAAx] le (retainedRowBudget s y h X D) ((num 64*E)*(num 3*R+num 3)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ widePay logs)
  have oneS : Γ ⊢[PRAAx] le one S := Common.one_le_mul _ _ (Common.one_le_succ _)
    (Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _))
  have total : Γ ⊢[PRAAx] le (num 3*R+num 3) (num 9*S) := by
    ipra_le 3 * sl scaled + 3 * sl oneS
  exact le_trans paid (mul_le_mul_left (num 64*E) total)

/-- Both actual report cutoffs can use the same reserve of eighteen
units on the harmonic scale for their nonprincipal row payment. -/
theorem report_retained_row_payment (N v q y H X D : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyN : Γ ⊢[PRAAx] le y (two*N))
    (hN : Γ ⊢[PRAAx] le one N) (hH : Γ ⊢[PRAAx] le one H)
    (hX : Γ ⊢[PRAAx] le two X) (hD : Γ ⊢[PRAAx] le one D)
    (hcount : Γ ⊢[PRAAx] le (retainedCount y) D) :
    let s := nonprincipalReportObservation v q y H
    let E := num 64*rowErrorDenominator (clock s) X D
    let F := fact (harmonicDyadicHorizon X D)
    let U := harmonicUnit X D
    Γ ⊢[PRAAx] le ((count q*retainedRowBudget s y (reportHT y) X D)*F)
      (E*(succ (count q)*((num 18*reportScale N)*U))) := by
  let s := nonprincipalReportObservation v q y H
  let E := num 64*rowErrorDenominator (clock s) X D
  let F := fact (harmonicDyadicHorizon X D)
  let U := harmonicUnit X D
  let S := reportScale N
  let A := retainedRowBudget s y (reportHT y) X D
  have geom := comparator_harmonic_geometry two X D Common.one_le_two hX hD
  have fac : Γ ⊢[PRAAx] le F (two*U) := (harmonic_dyadic_unit_bounds geom.andE₁ geom.andE₂).andE₁
  have row : Γ ⊢[PRAAx] le A (E*(num 9*S)) := report_retained_row_allowance N v q y H X D hy hyN hN hH hcount
  change Γ ⊢[PRAAx] le ((count q*A)*F) (E*(succ (count q)*((num 18*S)*U)))
  exact le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul
    (Common.mul_le_mul (le_succ_self (count q)) row) fac)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportRows
