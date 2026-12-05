import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCoreReading

/-!
# Disk error of the literal split principal polynomial
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_add eval_succ)
open StandardGaussian (readGaussian readRational)
open StandardGaussianFiniteFolds (bufferPolynomial)
open FiniteCauchyApproximation (shifted)
open GaussianGridRootBudget (eval_shifted_eq_eval_centered)
open QuarticTaylorApproximation (anchor terms magnitude innerRadius outerRadius anchor_ge)
open PrincipalApproximantBounds (norm_principal_outer_disk)
open PrincipalTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuadraticTaylorSplit (horizon diskCost splitStage read_diskCost)
open PrincipalTaylorSplit (source source_length read_flag reportPolynomial reportPolynomial_eval)
open DirichletCharacter Metric
open scoped Fm

variable {n : ℕ}

theorem source_eval (q J k : PTm n) (e : Fin n → ℕ) (x : ℂ) :
    (bufferPolynomial (source q J k) e).eval x =
      (computedApproximant (termValue q e) (termValue J e) (termValue k e)).eval
        (x+(anchor (termValue J e) : ℂ)) := by
  rw [source,PrincipalTaylorScheduledTable.scheduledTable,GaussianTaylorRows.bufferPolynomial_eq,
    QuarticTaylorBudgets.read_termCountFor,QuarticTaylorBudgets.read_coefficientPrecisionFor,
    computedApproximant,eval_shifted_eq_eval_centered _ (anchor (termValue J e) : ℂ),add_sub_cancel_right]
  rfl

theorem leading_l1_bound (q J K : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e)
    (h : naturalTerms.Holds (GaussianTaylorSplitCore.status (source q J K) (horizon q J K) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead (source q J K) (horizon q J K))) e ≤
      2*((magnitude (termValue q e) (termValue J e) : ℝ)+1) := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  let C := source q J K
  let B := horizon q J K
  let N := QuarticTaylorBudgets.termCountFor q J K
  let s := QuarticTaylorBudgets.coefficientPrecisionFor q J K
  let Q := termValue q e
  let H := termValue J e
  let M : ℝ := magnitude Q H
  apply GaussianTaylorSplitCoreReading.lead_l1_le_of_entry_bound C B e h
  intro i hi
  let j := termValue N e-(termValue i e+1)
  have hlen : termValue N e = termValue (succ B) e := by
    have h₁ := StandardArithmetic.eval_eq e (PrincipalTaylorScheduledTable.scheduled_length q J K)
    have h₂ := StandardArithmetic.eval_eq e (source_length q J K)
    exact h₁.symm.trans h₂
  have hentry : readGaussian (entry C i) e =
      PrincipalTaylorCoefficientError.computedCoefficient Q H (termValue s e) j :=
    GaussianTaylorRows.read_entry PrincipalTaylorCoefficientProgram.scheduledCoefficientF
      N q J s i e (hi.trans_eq hlen.symm)
  have hR : 1 ≤ outerRadius H := by
    unfold outerRadius
    linarith only [anchor_ge H]
  have hM : ∀ z ∈ sphere (anchor H : ℂ) (outerRadius H), ‖LFunctionTrivChar₁ Q z‖ ≤ M :=
    fun z hz => norm_principal_outer_disk Q H (mem_closedBall.2 (mem_sphere.1 hz).le)
  have htrue :
      ‖FiniteCauchyApproximation.coefficient (LFunctionTrivChar₁ Q) (anchor H : ℂ) (outerRadius H) j‖ ≤ M :=
    (FiniteCauchyApproximation.norm_coefficient_le _ _ (zero_lt_one.trans_le hR) hM j).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg (magnitude Q H))
        (pow_le_one₀ (by positivity) ((inv_le_one₀ (zero_lt_one.trans_le hR)).2 hR)))
  have hcoeff := PrincipalTaylorCoefficientError.computedCoefficient_error Q H (termValue s e) j
  have herr := hcoeff.trans ((div_le_one (by positivity)).2
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  rw [hentry]
  exact ((norm_le_norm_sub_add _ _).trans (_root_.add_le_add herr htrue)).trans_eq (_root_.add_comm _ _)

/-- The common split clock pays a coefficient error even at the
nominal horizon's power of its budget radius. -/
theorem split_schedule_payment (q J k : PTm n) (e : Fin n → ℕ) (ℓ : ℝ)
    (hℓ : ℓ ≤ 2*((magnitude (termValue q e) (termValue J e) : ℝ)+1)) :
    ℓ/(2 : ℝ)^(termValue (splitStage q J k) e)*
      ((anchor (termValue J e) : ℝ)+1)^(terms (termValue q e) (termValue J e) (termValue k e+1)) ≤
      (1/2 : ℝ)^(termValue k e+1) :=
  GaussianTaylorSplitCoreReading.split_schedule_payment_of_cost
    (diskCost q J k) (splitStage q J k) e (termValue q e) (termValue J e) (termValue k e) ℓ
    (read_diskCost q J k e) (by rw [splitStage,eval_add,eval_succ]) hℓ

/-- The common rational split schedule pays the disk charge using the
actual buffer horizon and an L1 bound on its selected leading value. -/
theorem split_disk_payment_of_lead_bound (q J k C B : PTm n) (e : Fin n → ℕ)
    (hlen : termValue (succ B) e = terms (termValue q e) (termValue J e) (termValue k e+1))
    (hℓ : readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead C B)) e ≤
      2*((magnitude (termValue q e) (termValue J e) : ℝ)+1)) :
    readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead C B)) e/
      (2 : ℝ)^(termValue (splitStage q J k) e)*
        ((anchor (termValue J e) : ℝ)+1)^(termValue (succ (GaussianTaylorSplitCore.degree C B)) e) ≤
      (1/2 : ℝ)^(termValue k e+1) :=
  GaussianTaylorSplitCoreReading.split_disk_payment_of_cost
    (diskCost q J k) (splitStage q J k) C B e (termValue q e) (termValue J e) (termValue k e)
    (read_diskCost q J k e) (by rw [splitStage,eval_add,eval_succ]) hlen hℓ

private theorem disk_payment (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e)
    (h : naturalTerms.Holds (GaussianTaylorSplitCore.status (source q J (succ k)) (horizon q J (succ k)) ≐ one) e) :
    let C := source q J (succ k)
    let B := horizon q J (succ k)
    readRational (GaussianRationalL1.qL1 (GaussianTaylorSplitCore.lead C B)) e/
      (2 : ℝ)^(termValue (splitStage q J k) e)*
        ((anchor (termValue J e) : ℝ)+1)^(termValue (succ (GaussianTaylorSplitCore.degree C B)) e) ≤
      (1/2 : ℝ)^(termValue k e+1) := by
  have hs := StandardArithmetic.eval_eq e (source_length (Γ := []) q J (succ k))
  have ht := StandardArithmetic.eval_eq e (PrincipalTaylorScheduledTable.scheduled_length (Γ := []) q J (succ k))
  have hlen := hs.symm.trans ht
  rw [QuarticTaylorBudgets.read_termCountFor,eval_succ] at hlen
  exact split_disk_payment_of_lead_bound q J k _ _ e hlen (leading_l1_bound q J (succ k) e hq h)

private theorem holds_one (u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (u ≐ one) e ↔ termValue u e = 1 := Iff.rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The actual translated rational factor product approximates the
regularized principal L-function on the report disk to the requested precision. -/
theorem reportPolynomial_error (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    letI : NeZero (termValue q e) := ⟨hq.ne'⟩
    ‖(reportPolynomial q J k e).eval z-LFunctionTrivChar₁ (termValue q e) z‖ ≤
      (1/2 : ℝ)^(termValue k e) := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  let C := source q J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  let r : ℝ := (anchor (termValue J e) : ℝ)+1
  have hs := (holds_one (GaussianTaylorSplitCore.status C B) e).2 (read_flag q J k e hq hk)
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ r := hz.trans (by unfold innerRadius r; linarith only)
  have he := GaussianTaylorSplitCoreReading.buffer_error C B t e
    (source_length q J (succ k)) hs hr hx (by positivity) (disk_payment q J k e hq hs)
  rw [source_eval,sub_add_cancel] at he
  have hc := computedApproximant_error (termValue q e) (termValue J e) (termValue k e+1) hz
  rw [reportPolynomial_eval q J k e z hq hk]
  rw [eval_succ] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add he hc).trans_eq (by rw [pow_succ]; ring))

/-- The actual returned principal split supplies the left-disk inputs
with the original radius and both original norm margins. -/
theorem report_disk_inputs (q J k : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hk : 3 ≤ termValue k e) (j : ℕ)
    (hj : j ≤ termValue J e) (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2) :
    (∀ z ∈ sphere c (63/32),
      ‖(reportPolynomial q J k e).eval z‖ ≤ 200*(termValue q e : ℝ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(reportPolynomial q J k e).eval c‖ := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  apply PrincipalApproximantBounds.principal_approximant_disk_inputs (termValue q e) j _ c hc hc'
  intro z hz
  have hJ : (j : ℝ) ≤ termValue J e := by exact_mod_cast hj
  have hheight : |c.im| ≤ (termValue J e : ℝ)+1/2 := hc'.trans (_root_.add_le_add hJ le_rfl)
  have hz' := QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) hc hheight hz
  have he := reportPolynomial_error q J k e hq (by omega) hz'
  exact he.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) hk).trans_eq (by norm_num))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorDiskError
