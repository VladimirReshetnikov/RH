import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCoreReading

/-!
# Disk value error of the actual scheduled rational split

The original-scale coefficient error is read in the ordinary complex
model, and combined with the computed Taylor value bound. The precision
is the literal disk-stage term and the polynomial uses the actual
translated roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open StandardArithmetic (eval_mul eval_add eval_pw eval_succ eval_two)
open StandardGaussian (readGaussian readRational readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial read_evaluate eval_numeral naturalPoint read_naturalPoint)
open QuarticTaylorDiskProgram (diskCost splitStage leading reportRoots)
open QuarticTaylorReturnedFactors (reportPolynomial reportPolynomial_eval buffer_eq_of_horner polynomial_eq_of_nat_evaluation)
open QuarticTaylorSplitProgram (source horizon lead degree status returnedPolynomial)
open QuarticTaylorApproximation (anchor terms magnitude innerRadius outerRadius)
open QuarticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuarticCharacterReading (character)
open Metric OneSidedSplitPolynomial OneSidedLeftMesh OneSidedLocalMajorant
open scoped Fm Interval BigOperators

variable {n : ℕ}

private theorem holds_eq (s t : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (s ≐ t) e ↔ termValue s e = termValue t e := Iff.rfl

private theorem read_magnitude (m J : PTm n) (e : Fin n → ℕ) :
    termValue (QuarticTaylorDiskProgram.magnitude m J) e =
      magnitude (4*termValue m e+1) (termValue J e) := by
  rw [QuarticTaylorDiskProgram.magnitude,eval_mul,eval_mul,eval_pw,eval_two,eval_numeral,
    eval_succ,QuarticCharacterReading.eval_qchP,eval_pw,eval_succ,eval_two,
    QuarticTaylorCoefficientReading.eval_anchor,magnitude]
  norm_num

private theorem read_diskCost (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (diskCost m J k) e =
      2*(magnitude (4*termValue m e+1) (termValue J e)+1)*
        (anchor (termValue J e)+1)^(terms (4*termValue m e+1) (termValue J e) (termValue k e+1)) := by
  rw [diskCost,eval_mul,eval_mul,eval_two,eval_succ,read_magnitude,eval_pw,eval_succ,
    QuarticTaylorCoefficientReading.eval_anchor,QuarticTaylorBudgets.read_termCount,eval_succ]

private theorem source_eval (m J k : PTm n) (e : Fin n → ℕ) (x : ℂ) :
    (bufferPolynomial (source m J k) e).eval x =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (x+(anchor (termValue J e) : ℂ)) := by
  let P := computedApproximant (termValue m e) (termValue J e) (termValue k e)
  let a : ℂ := anchor (termValue J e)
  have he : bufferPolynomial (source m J k) e = P.comp (Polynomial.X+Polynomial.C a) := by
    apply polynomial_eq_of_nat_evaluation
    intro j
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    have h := QuarticTaylorScheduledTable.read_scheduled m J k (naturalPoint (num j)) e
    rw [read_evaluate,read_naturalPoint,eval_numeral] at h
    exact h
  rw [he,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]

private theorem leading_l1_bound (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (lead m J (succ k))) e ≤
      2*((magnitude (4*termValue m e+1) (termValue J e) : ℝ)+1) := by
  let K := succ k
  let C := source m J K
  let N := QuarticTaylorBudgets.termCount m J K
  let s := QuarticTaylorBudgets.coefficientPrecision m J K
  apply GaussianTaylorSplitCoreReading.lead_l1_le_of_entry_bound C (horizon m J K) e h
  intro i hi
  let j := termValue N e-(termValue i e+1)
  have hlen : termValue N e = termValue (succ (horizon m J K)) e := by
    have h₁ := StandardArithmetic.eval_eq e (QuarticTaylorScheduledTable.scheduled_length m J K)
    have h₂ := StandardArithmetic.eval_eq e (QuarticTaylorSplitProgram.source_length m J K)
    exact h₁.symm.trans h₂
  have hentry : readGaussian (entry C i) e =
      QuarticTaylorCoefficientError.computedCoefficient (termValue m e) (termValue J e) (termValue s e) j := by
    have he : ([] : List (Fm PTm n)) ⊢[PRAAx] entry C i ≐
        entry (QuarticTaylorCoefficientTable.table N m J s) i :=
      entry_congr (QuarticTaylorCoefficientTable.table_at N m J s) (.eqRefl _)
    rw [readGaussian_congr e he]
    exact QuarticTaylorTableReading.read_entry N m J s i e (hi.trans_eq hlen.symm)
  have htrue := QuarticTaylorApproximation.cauchy_coefficient_norm_le (termValue m e) (termValue J e) hm j
  have hcoeff := QuarticTaylorCoefficientError.computedCoefficient_error
    (termValue m e) (termValue J e) (termValue s e) j hm
  have herr := hcoeff.trans ((div_le_one (by positivity)).2
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  rw [← hentry] at herr
  exact ((norm_le_norm_sub_add _ _).trans (_root_.add_le_add herr htrue)).trans_eq (_root_.add_comm _ _)

private theorem disk_payment (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (lead m J (succ k))) e/
      (2 : ℝ)^(termValue (splitStage m J k) e)*
        ((anchor (termValue J e) : ℝ)+1)^(termValue (succ (degree m J (succ k))) e) ≤
      (1/2 : ℝ)^(termValue k e+1) := by
  let K := succ k
  have hlen : termValue (succ (horizon m J K)) e = terms (4*termValue m e+1) (termValue J e) (termValue k e+1) := by
    have hs := StandardArithmetic.eval_eq e (QuarticTaylorSplitProgram.source_length (Γ := []) m J K)
    have ht := StandardArithmetic.eval_eq e (QuarticTaylorScheduledTable.scheduled_length (Γ := []) m J K)
    have h' := hs.symm.trans ht
    rwa [QuarticTaylorBudgets.read_termCount,eval_succ] at h'
  exact GaussianTaylorSplitCoreReading.split_disk_payment_of_cost
    (diskCost m J k) (splitStage m J k) (source m J K) (horizon m J K) e
    (4*termValue m e+1) (termValue J e) (termValue k e)
    (read_diskCost m J k e) (by rw [splitStage,eval_add,eval_succ]) hlen
    (leading_l1_bound m J k e hm h)

private theorem split_buffer_error (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e)
    {x : ℂ} (hx : ‖x‖ ≤ innerRadius (termValue J e)) :
    ‖(bufferPolynomial (returnedPolynomial m J (succ k) (splitStage m J k)) e).eval x-
      (bufferPolynomial (source m J (succ k)) e).eval x‖ ≤ (1/2 : ℝ)^(termValue k e+1) := by
  let K := succ k
  let T := splitStage m J k
  have hrun : ([] : List (Fm PTm n)) ⊢[PRAAx]
      QuarticTaylorSplitProgram.run m J K T ≐ GaussianTaylorSplitCore.run (source m J K) (horizon m J K) T :=
    (QuarticTaylorSplitProgram.program_at m J K T).eqTrans
      (GaussianTaylorSplitCore.program_at (source m J K) (horizon m J K) T).eqSymm
  have hpoly : ([] : List (Fm PTm n)) ⊢[PRAAx]
      returnedPolynomial m J K T ≐ GaussianTaylorSplitCore.returnedPolynomial (source m J K) (horizon m J K) T := by
    unfold returnedPolynomial QuarticTaylorSplitProgram.returnedMonic QuarticTaylorSplitProgram.returnedLead
      GaussianTaylorSplitCore.returnedPolynomial GaussianTaylorSplitCore.returnedMonic GaussianTaylorSplitCore.returnedLead
    ipra_congr (GaussianRationalCoefficientScaling.scaled (var 0) (var 1) : PTm 2)
      with [congrSnd (congrSnd (congrSnd hrun)), congrFst (congrSnd hrun)]
  have hbuf : bufferPolynomial (returnedPolynomial m J K T) e =
      bufferPolynomial (GaussianTaylorSplitCore.returnedPolynomial (source m J K) (horizon m J K) T) e :=
    buffer_eq_of_horner e fun u => readGaussian_congr e (GaussianRationalFiniteRoots.evaluate_congr hpoly (.eqRefl u))
  rw [hbuf]
  exact GaussianTaylorSplitCoreReading.buffer_error (source m J K) (horizon m J K) T e
    (QuarticTaylorSplitProgram.source_length m J K) h (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (hx.trans (by unfold innerRadius; linarith only)) (by positivity) (disk_payment m J k e hm h)

/-- At any requested precision k≥2, the actual translated split polynomial
approximates the quartic L-function on the original inner disk. -/
theorem reportPolynomial_error (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    ‖(reportPolynomial m J k e).eval z-(character (termValue m e) hm).LFunction z‖ ≤
      (1/2 : ℝ)^(termValue k e) := by
  have hk' : 3 ≤ termValue (succ k) e := by rw [eval_succ]; omega
  have hs : naturalTerms.Holds (status m J (succ k) ≐ one) e := (holds_eq _ _ e).2
    (QuarticTaylorSplitSuccessReading.read_scheduled_flag m J (succ k) e hm hk')
  have he := split_buffer_error m J k e hm hs hz
  rw [source_eval,sub_add_cancel] at he
  have hc := computedApproximant_error (termValue m e) (termValue J e) (termValue k e+1) hm hz
  rw [reportPolynomial_eval m J k e z hs]
  rw [eval_succ] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add he hc).trans_eq (by rw [pow_succ]; ring))

/-- The original left disk magnitude and center guards hold for this
particular computed split whenever the requested precision is at most an eighth. -/
theorem report_disk_inputs (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) (j : ℕ)
    (hj : j ≤ termValue J e) (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2) :
    (∀ z ∈ sphere c (63/32),
      ‖(reportPolynomial m J k e).eval z‖ ≤ 200*(4*termValue m e+1 : ℕ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(reportPolynomial m J k e).eval c‖ := by
  apply QuarticApproximantDiskBounds.approximant_disk_inputs (termValue m e) j hm _ c hc hc'
  intro z hz
  have hJ : (j : ℝ) ≤ termValue J e := by exact_mod_cast hj
  have hheight : |c.im| ≤ (termValue J e : ℝ)+1/2 := hc'.trans (_root_.add_le_add hJ le_rfl)
  have hmem := QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) hc hheight hz
  have hb := reportPolynomial_error m J k e hm (by omega) hmem
  exact hb.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) hk).trans_eq (by norm_num))

/-- The checked weighted left-line receiver applies to the actual
translated root list produced from the scheduled table. -/
theorem report_weighted_left_line {β : Type*} (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) (Y : ℕ)
    (bins : Finset β) (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hheight : ∀ b ∈ bins, |(center b).im| ≤ (index b : ℝ)+1/2)
    (hindex : ∀ b ∈ bins, index b ≤ termValue J e) :
    let s := Finset.range (termValue (length (reportRoots m J k)) e)
    let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
    let leadingValue := readGaussian (leading m J k) e
    let N := meshDivisions s.card (termValue J e) Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leadingValue 0 ⟨abscissa N i,t⟩‖)) ≤
        2800*(∑ b ∈ bins, weight b*Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(index b+8)^2)) := by
  let s := Finset.range (termValue (length (reportRoots m J k)) e)
  let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  have hApprox : ∀ b ∈ bins, ∀ z ∈ closedBall (center b) (63/32),
      ‖(splitPolynomial s α leadingValue).eval z-(character (termValue m e) hm).LFunction z‖ ≤ 1/8 := by
    intro b hb z hz
    have hJ : (index b : ℝ) ≤ termValue J e := by exact_mod_cast hindex b hb
    have hh := (hheight b hb).trans (_root_.add_le_add hJ (show (1/2 : ℝ) ≤ 1/2 from le_rfl))
    have hb' := reportPolynomial_error m J k e hm (by omega)
      (QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) (hcre b hb) hh hz)
    exact hb'.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) hk).trans_eq (by norm_num))
  exact QuarticApproximantDiskBounds.select_weighted_phi_of_quartic_approximation s bins α
    leadingValue (termValue m e) (termValue J e) Y hm bottom weight index center
    hw hcre hcim hheight hApprox

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskError
