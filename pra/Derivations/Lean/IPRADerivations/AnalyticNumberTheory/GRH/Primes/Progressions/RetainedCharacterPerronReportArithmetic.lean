import IPRADerivations.Analysis.Gamma.EulerProducts.GammaEulerConstantName
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedCrossedRootReportScale
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedPrincipalFiniteEulerSchedule

/-! Arithmetic allowances for the actual report widths and logarithm clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportArithmetic

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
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
  have bounds := report_dyadic_guards N y hy hyn
  let Z := y+h
  have hb : Γ ⊢[PRAAx] le (binaryLength Z) (two*L) := by
    refine (lt_or_le (two*L) (binaryLength Z)).orE ?_ Prf.hyp0
    exact .botE _ ((binary_length_minimal Z _ Prf.hyp0).impE bounds.andE₂.andE₂.wk)
  have hs : Γ ⊢[PRAAx] le h (succ (isqrt y)) :=
    le_congr (.eqRefl _) (succ_eq_add_one _).eqSymm
      (add_le_add_left (isqrt y) (GaussianRationalMonicReconstruction.monus_le_left _ _))
  have larger : Γ ⊢[PRAAx] le L (L*L) :=
    le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L bounds.andE₁)
  exact le_congr (.eqRefl _) (by ipra_ring)
    (Common.mul_le_mul hs (le_trans hb (mul_le_mul_left two larger)))

private theorem mesh_of_dyadic_bound {p d y : PTm n}
    (hy : Γ ⊢[PRAAx] le y (unit d)) (hp : Γ ⊢[PRAAx] le d p) :
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh p) := by
  have h : Γ ⊢[PRAAx] le (succ y) (unit p+unit p) :=
    le_congr (succ_eq_add_one y).eqSymm (.eqRefl _)
      (add_le_add₂ (le_trans hy (unit_monotone hp)) (unit_positive p))
  exact le_trans h (le_of_eq_add (d := two*unit p) (by
    unfold GammaEulerConstantName.mesh GammaEulerConstantName.unit unit
    ipra_ring))

/-- The actual principal log clock is long enough for every row of the cutoff. -/
theorem principal_report_log_mesh (N q y : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let p := sampleClock q (reportJT q y) (reportLT N)
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh p) := by
  intro p
  let s := observation q (reportJT q y)
  have covered : Γ ⊢[PRAAx] le y (unit (two*shell s)) :=
    le_trans (le_add_right y (reportHT y)) (report_ramp_covered q y hq)
  have fit : Γ ⊢[PRAAx] le (two*shell s) (clock s) :=
    le_of_eq_add (d := succ s+num 17+shell s) (by unfold clock; ipra_ring)
  exact mesh_of_dyadic_bound covered (le_trans fit (le_add_left _ _))

/-- The actual nonprincipal log clock is long enough for every row of
the cutoff. The displayed observation is the one used by the report fold. -/
theorem nonprincipal_report_log_mesh (v q y H : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    let s := observationPrecision (succ (valueClock v y (reportHT y) H)) q (reportJT q y)
    Γ ⊢[PRAAx] le (succ y) (GammaEulerConstantName.mesh (clock s)) := by
  intro s
  let h := reportHT y
  let b := two*H*weightNumerator y h
  let d := strictBinaryLength b
  have cube : Γ ⊢[PRAAx] le y (phaseBudget y h) :=
    le_trans (le_base_pw (Common.one_le_succ (num 2))) (le_add_left _ _)
  have b₀ : Γ ⊢[PRAAx] le one ((two*H)*num 3) :=
    positive_product _ _ (positive_product _ _ Common.one_le_two hH) (Common.one_le_succ (num 2))
  have grow : Γ ⊢[PRAAx] le y b :=
    le_congr (one_mul _) (by dsimp only [b,weightNumerator]; ipra_ring) (Common.mul_le_mul b₀ cube)
  have logBound : Γ ⊢[PRAAx] le b (unit d) :=
    le_trans (le_trans (Common.le_add_monus b one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have atValue : Γ ⊢[PRAAx] le d (valueClock v y h H) := le_add_left _ _
  have atObservation : Γ ⊢[PRAAx] le (valueClock v y h H) s :=
    le_trans (le_succ_self _) (le_trans (le_add_right _ _) (le_add_right _ _))
  have atClock : Γ ⊢[PRAAx] le s (clock s) :=
    le_trans (le_succ_self s) (le_add_right _ _)
  exact mesh_of_dyadic_bound (le_trans grow logBound) (le_trans atValue (le_trans atObservation atClock))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronReportArithmetic
