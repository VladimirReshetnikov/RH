import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCoreReading
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticContourInputs

/-!
# Disk error of the literal split quadratic polynomial
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_add eval_succ eval_eq_single)
open StandardGaussian (readGaussian readRational)
open StandardGaussianFiniteFolds (bufferPolynomial)
open FiniteCauchyApproximation (shifted)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open QuarticTaylorApproximation (anchor terms magnitude innerRadius)
open QuadraticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuadraticTaylorSplit (source horizon diskCost splitStage source_length read_diskCost read_flag reportPolynomial reportPolynomial_eval)
open QuadraticCharacterReading (character character_ne_principal)
open Set
open OneSidedLeftMesh (abscissa meshDivisions safetyRadius)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLocalMajorant (phi)
open QuarticTaylorContour (bins bottom weight)
open scoped Fm BigOperators Interval

variable {n : ℕ}

private theorem source_eval (q J k : PTm n) (e : Fin n → ℕ) (x : ℂ) :
    (bufferPolynomial (source q J k) e).eval x =
      (computedApproximant (termValue q e) (termValue J e) (termValue k e)).eval
        (x+(anchor (termValue J e) : ℂ)) := by
  rw [source,QuadraticTaylorScheduledTable.scheduledTable,GaussianTaylorRows.bufferPolynomial_eq,
    QuarticTaylorBudgets.read_termCountFor,QuarticTaylorBudgets.read_coefficientPrecisionFor,
    computedApproximant,eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]
  rfl

private theorem leading_l1_bound (q J K : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (h : naturalTerms.Holds (GaussianTaylorSplitCore.status (source q J K) (horizon q J K) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead (source q J K) (horizon q J K))) e ≤
      2*((magnitude (termValue q e) (termValue J e) : ℝ)+1) := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let C := source q J K
  let N := QuarticTaylorBudgets.termCountFor q J K
  let s := QuarticTaylorBudgets.coefficientPrecisionFor q J K
  let χ := character (termValue q e) hq
  have hχ : χ ≠ 1 := character_ne_principal (termValue q e) hq hq₂
  apply GaussianTaylorSplitCoreReading.lead_l1_le_of_entry_bound C (horizon q J K) e h
  intro i hi
  let j := termValue N e-(termValue i e+1)
  have hlen := StandardArithmetic.eval_eq e (Common.pos_of_one_le (Γ := []) (QuarticTaylorBudgets.termCountFor_positive q J K))
  have hentry : readGaussian (entry C i) e =
      QuadraticTaylorCoefficientError.computedCoefficient (termValue q e) (termValue J e) (termValue s e) j :=
    GaussianTaylorRows.read_entry QuadraticTaylorCoefficient.scheduledCoefficientF N q J s i e
      (hi.trans_eq hlen.symm)
  have htrue := QuarticTaylorApproximation.nonprincipal_cauchy_coefficient_norm_le χ hχ (termValue J e) j
  have hcoeff := QuadraticTaylorCoefficientError.computedCoefficient_error
    (termValue q e) (termValue J e) (termValue s e) j hq hq₂
  have herr := hcoeff.trans ((div_le_one (by positivity)).2
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  rw [← hentry] at herr
  exact ((norm_le_norm_sub_add _ _).trans (_root_.add_le_add herr htrue)).trans_eq (_root_.add_comm _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The actual translated rational factor product approximates the
quadratic L-function on the report disk to the requested precision. -/
theorem reportPolynomial_error (q J k : PTm n) (e : Fin n → ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
    ‖(reportPolynomial q J k e).eval z-(character (termValue q e) hq).LFunction z‖ ≤
      (1/2 : ℝ)^(termValue k e) := by
  letI : NeZero (termValue q e) := ⟨hq.ne_zero⟩
  let C := source q J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  have hs : naturalTerms.Holds (GaussianTaylorSplitCore.status C B ≐ one) e :=
    (GaussianTaylorSplitCoreReading.holds_one _ e).2 (read_flag q J k e hq hq₂ hk)
  have hterm := QuadraticTaylorSplit.read_succ_horizon q J (succ k) e
  rw [eval_succ] at hterm
  rw [reportPolynomial_eval q J k e z hq hq₂ hk]
  exact GaussianTaylorSplitCoreReading.split_target_error_of_cost
    (diskCost q J k) t C B e (termValue q e) (termValue J e) (termValue k e)
    (source_length q J (succ k)) hs (read_diskCost q J k e)
    (by dsimp only [t]; rw [splitStage,eval_add,eval_succ]) hterm (leading_l1_bound q J (succ k) e hq hq₂ hs)
    hz (by dsimp only [C]; rw [source_eval,sub_add_cancel,eval_succ])
    (computedApproximant_error (termValue q e) (termValue J e) (termValue k e+1) hq hq₂ hz)

/-- The returned rational split itself supplies the original left, top
and bottom lines with their original clearance and cost bounds. -/
theorem select_report_lines (q J k : PTm n) (e : Fin n → ℕ) (H Y : ℕ)
    (hq : Nat.Prime (termValue q e)) (hq₂ : termValue q e ≠ 2)
    (hJ : 1 ≤ termValue J e) (hk : 3 ≤ termValue k e) :
    let R := QuadraticTaylorSplit.reportRoots q J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let lead := readGaussian (QuadraticTaylorSplit.leading q J k) e
    let jMax := termValue J e
    let d := fun j : ℕ => Real.log (1600*(termValue q e : ℝ)*(j+8)^2)
    let N := meshDivisions ids.card jMax Y
    let M := horizontalDivisions ids.card
    ∃ a ≤ N, ∃ b ≤ M,
      let c := abscissa N a
      let T := height jMax M b
      c ∈ Icc (1/4) (3/8) ∧ T ∈ Icc (jMax : ℝ) (jMax+1) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |c-(α i).re|) ∧
      (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧ safetyRadius ids.card < |-T-(α i).im|) ∧
      (∑ v ∈ bins jMax, weight H v.1*(∫ t in bottom v..(bottom v+1),
        ‖phi ids α lead 0 ⟨c,t⟩‖)) ≤ 2800*(∑ v ∈ bins jMax, weight H v.1*d v.1) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,T⟩‖)+
        (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,-T⟩‖) ≤ 7200*d jMax := by
  dsimp only
  let R := QuadraticTaylorSplit.reportRoots q J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => readGaussian (entry R (num i)) e
  let lead := readGaussian (QuadraticTaylorSplit.leading q J k) e
  refine QuadraticContourInputs.select_quadratic_lines ids α lead (termValue q e) (termValue J e)
    H Y hq hq₂ hJ ?_
  intro z hz
  have h := reportPolynomial_error q J k e hq hq₂ (by omega) hz
  exact h.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hk).trans_eq
    (by norm_num))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuadraticTaylorDiskError
