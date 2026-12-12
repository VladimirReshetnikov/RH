import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerConstantName
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedPrincipalFiniteEulerSchedule

/-! Arithmetic allowances for the actual report widths and logarithm clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open OneSidedReportScaleTerms (reportHT reportJT reportLT)
open QuarticTaylorBudgets (strictBinaryLength)
open RetainedCrossedRootReportScale (report_dyadic_guards)
open RetainedPrincipalFiniteEulerSchedule (observation sampleClock report_ramp_covered)
open RetainedPrimePowerEulerName (clock shell)
open RetainedRightContourKernelError (phaseBudget)
open RetainedRightContourValueTransfer (valueClock weightNumerator)
open RetainedRightScheduledEulerQuotient (observationPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Unsmoothing on the actual report interval uses at most twice the root scale. -/
theorem report_unsmoothing_scale (N y : PTm n)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*N)) :
    let h := reportHT y
    let L := reportLT N
    Γ ⊢[PRAAx] le (h*binaryLength (y+h)) (two*(succ (isqrt y)*(L*L))) := by
  intro h L
  ipra_rcases report_dyadic_guards N y hy hyn as ⟨hL1, _, hZ⟩
  have hb : Γ ⊢[PRAAx] le (binaryLength (y+h)) (two*L) := by
    ipra_rcases lt_or_le (two*L) (binaryLength (y+h)) as hlt | hle with [hZ]
    · exact .botE _ ((binary_length_minimal (y+h) _ hlt).impE hZ)
    · exact hle
  have hs : Γ ⊢[PRAAx] le h (succ (isqrt y)) := by
    dsimp only [h, reportHT]
    ipra_le! with [GaussianRationalMonicReconstruction.monus_le_left one (eqb (isqrt y*isqrt y) y)]
  ipra_le! with [hb, hs, hL1]

private theorem mesh_of_dyadic_bound {p d y : PTm n}
    (hy : Γ ⊢[PRAAx] le y (unit d)) (hp : Γ ⊢[PRAAx] le d p) :
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh p) := by
  have hm := unit_monotone hp
  have hu : Γ ⊢[PRAAx] le one (unit p) := by ipra_pos
  dsimp only [GammaEulerConstantName.mesh, GammaEulerConstantName.unit]
  dsimp only [unit] at hy hm hu
  ipra_le! with [hy, hm, hu]

/-- The actual principal log clock is long enough for every row of the cutoff. -/
theorem principal_report_log_mesh (N q y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let p := sampleClock q (reportJT q y) (reportLT N)
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh p) := by
  intro p
  have fit : Γ ⊢[PRAAx] le (two*shell (observation q (reportJT q y))) p := by
    dsimp only [p, sampleClock, clock]
    ipra_le!
  exact mesh_of_dyadic_bound (le_trans (le_add_right y (reportHT y)) (report_ramp_covered q y hq)) fit

/-- The actual nonprincipal log clock is long enough for every row of
the cutoff. The displayed observation is the one used by the report fold. -/
theorem nonprincipal_report_log_mesh (v q y H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let s := observationPrecision (succ (valueClock v y (reportHT y) H)) q (reportJT q y)
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh (clock s)) := by
  intro s
  let h := reportHT y
  let b := two*H*weightNumerator y h
  let d := strictBinaryLength b
  have hpow : Γ ⊢[PRAAx] le y (pw y (num 3)) := le_base_pw (by ipra_pos)
  have grow : Γ ⊢[PRAAx] le y b := by
    dsimp only [b, weightNumerator, phaseBudget]
    ipra_le! with [hH, hpow]
  have logBound : Γ ⊢[PRAAx] le b (unit d) := by
    dsimp only [d, strictBinaryLength, unit]
    ipra_le! with [Common.le_add_monus b (succ zero), (binary_length_correct (two+monus b (succ zero))).andE₁]
  have fit : Γ ⊢[PRAAx] le d (clock s) := by
    dsimp only [s, clock, observationPrecision, valueClock]
    ipra_le!
  exact mesh_of_dyadic_bound (by ipra_le! with [grow, logBound]) fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportArithmetic
