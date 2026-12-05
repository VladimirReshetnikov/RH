import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorSplitCore
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.StandardGaussianCoefficientError

/-!
# Value error of a successful tagged rational split
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCoreReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open StandardArithmetic (eval_pw eval_succ eval_two eval_eq_single holds_le)
open StandardGaussian (readRational readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial read_eq_of_value_eq)
open StandardGaussianCoefficientError (read_rationalLE read_multiply read_eta norm_eval_sub_le)
open QuarticTaylorReturnedFactors (buffer_eq_of_horner)
open GaussianTaylorSplitCore
open scoped Fm

variable {n : ℕ}

private theorem holds_two (A B : Fm PTm n) (e : Fin n → ℕ)
    (hA : naturalTerms.Holds A e) (hB : naturalTerms.Holds B e) :
    ∀ φ ∈ [A,B], naturalTerms.Holds φ e := by
  intro φ hφ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hφ
  rcases hφ with rfl | rfl
  · exact hA
  · exact hB

/-- The scaled coefficient budget controls the evaluated split on a disk.
The successful constant case has zero error. -/
theorem buffer_error (S bound t : PTm n) (e : Fin n → ℕ)
    (hlen : ([] : List (Fm PTm n)) ⊢[PRAAx] length S ≐ succ bound)
    (h : naturalTerms.Holds (status S bound ≐ one) e) {x : ℂ} {r ε : ℝ}
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hε : 0 ≤ ε)
    (hpayment : readRational (GaussianRationalL1.qL1 (lead S bound)) e/
      (2 : ℝ)^(termValue t e)*r^(termValue (succ (degree S bound)) e) ≤ ε) :
    ‖(bufferPolynomial (returnedPolynomial S bound t) e).eval x-
      (bufferPolynomial S e).eval x‖ ≤ ε := by
  let d := degree S bound
  let C := trim S bound
  let D := returnedPolynomial S bound t
  rcases Nat.eq_zero_or_pos (termValue d e) with hd | hd
  · have hd' : naturalTerms.Holds (d ≐ zero) e := hd.trans (StandardArithmetic.eval_zero e).symm
    have he : bufferPolynomial D e = bufferPolynomial S e := by
      apply buffer_eq_of_horner e
      intro z
      have heq : [d ≐ zero,status S bound ≐ one] ⊢[PRAAx] evaluate D z ≐ evaluate S z :=
        constant_evaluation S bound t z hlen.wk.wk Prf.hyp0.wk Prf.hyp0
      have hv := naturalTerms_sound heq e (holds_two _ _ e hd' h)
      exact read_eq_of_value_eq e hv
    change ‖(bufferPolynomial D e).eval x-(bufferPolynomial S e).eval x‖ ≤ _
    rw [he,sub_self,norm_zero]
    exact hε
  · have hg : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 (by change 1 ≤ termValue d e; omega)
    have hp : [le one d,status S bound ≐ one] ⊢[PRAAx]
        RationalArgmin.rationalLE
          (coefficientNorm (subCoefficients C D (succ d)))
          (RationalArithmetic.multiply (GaussianRationalL1.qL1 (lead S bound))
            (GaussianFactorBudget.eta one (pw two t))) :=
      QuarticTaylorSplitError.returned_coefficient_error_for S bound t Prf.hyp0.wk Prf.hyp0
    have hnorm := read_rationalLE _ _ e (naturalTerms_sound hp e (holds_two _ _ e hg h))
    have hden := GaussianFactorBudget.power_positive (Γ := ([] : List (Fm PTm n)))
      two t (le_succ_self one)
    rw [read_multiply,read_eta _ _ e hden,eval_pw,eval_two] at hnorm
    have h₁ : termValue (one : PTm n) e = 1 := rfl
    rw [h₁,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_one_div] at hnorm
    have hC : termValue (length C) e = termValue (succ d) e :=
      StandardArithmetic.eval_eq e (GaussianRationalPolynomialDegree.trimmed_length _ _)
    have hD' : [status S bound ≐ one] ⊢[PRAAx] length D ≐ succ d :=
      (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
        (returned_monic_length S bound t Prf.hyp0)
    have hD := eval_eq_single e h hD'
    have htrim : bufferPolynomial C e = bufferPolynomial S e := by
      apply buffer_eq_of_horner e
      intro u
      exact readGaussian_congr e (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ u hlen)
    have hb := norm_eval_sub_le C D (succ d) e hC hD hr hx
    rw [htrim,norm_sub_rev] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_right hnorm (pow_nonneg (zero_le_one.trans hr) _)).trans
      hpayment)

/-- The original leading entry has its source value after trimming and recoding. -/
theorem lead_l1_le_of_entry_bound (S bound : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (status S bound ≐ one) e) {M : ℝ}
    (hentry : ∀ i : PTm n, termValue i e < termValue (succ bound) e →
      ‖StandardGaussian.readGaussian (LeanProofs.IPRA.Foundations.MasterCertificate.entry S i) e‖ ≤ M) :
    readRational (GaussianRationalL1.qL1 (lead S bound)) e ≤ 2*M := by
  let i := GaussianRationalPolynomialDegree.first S bound
  have hin := naturalTerms_sound (GaussianRationalPolynomialDegree.found_of_flag_one S bound
    (Γ := [status S bound ≐ one]) Prf.hyp0) e (by simpa using h)
  have hi := (StandardArithmetic.holds_lt _ _ e).1 hin
  have hre := eval_eq_single e h (GaussianRationalPolynomialDegree.trimmed_head S bound
    (Γ := [status S bound ≐ one]) Prf.hyp0)
  change termValue (lead S bound) e = termValue (GaussianTranslatedNonconstant.recode
    (LeanProofs.IPRA.Foundations.MasterCertificate.entry S i)) e at hre
  rw [StandardGaussianCoefficientError.read_qL1,read_eq_of_value_eq e hre,
    GaussianTranslatedNonconstant.recode,ComplexPhaseReading.read_qadd,
    StandardGaussianFiniteFolds.read_qzero,_root_.zero_add]
  exact (_root_.add_le_add ((Complex.abs_re_le_norm _).trans (hentry i hi))
    ((Complex.abs_im_le_norm _).trans (hentry i hi))).trans_eq (by ring)

set_option maxHeartbeats 300000 in
/-- Any binary-length split clock pays a coefficient error at the
nominal horizon's power of its budget radius. -/
theorem split_schedule_payment_of_cost (cost stage : PTm n) (e : Fin n → ℕ)
    (qVal hgt kVal : ℕ) (ℓ : ℝ)
    (hcost : termValue cost e =
      2*(QuarticTaylorApproximation.magnitude qVal hgt+1)*
        (QuarticTaylorApproximation.anchor hgt+1)^
          (QuarticTaylorApproximation.terms qVal hgt (kVal+1)))
    (hstage : termValue stage e =
      kVal+1+termValue (QuarticTaylorBudgets.strictBinaryLength cost) e)
    (hℓ : ℓ ≤ 2*((QuarticTaylorApproximation.magnitude qVal hgt : ℝ)+1)) :
    ℓ/(2 : ℝ)^(termValue stage e)*
      ((QuarticTaylorApproximation.anchor hgt : ℝ)+1)^
        (QuarticTaylorApproximation.terms qVal hgt (kVal+1)) ≤
      (1/2 : ℝ)^(kVal+1) := by
  let N := QuarticTaylorApproximation.terms qVal hgt (kVal+1)
  let r : ℝ := (QuarticTaylorApproximation.anchor hgt : ℝ)+1
  let M : ℝ := QuarticTaylorApproximation.magnitude qVal hgt
  let l := termValue (QuarticTaylorBudgets.strictBinaryLength cost) e
  have hl := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (termValue cost e)).le
  rw [← QuarticTaylorBudgets.read_strictBinaryLength _ e,hcost] at hl
  have hc : 2*(M+1)*r^N ≤ (2 : ℝ)^l := by
    have ht := Nat.cast_le (α := ℝ).2 hl
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,M,r,N,l] using ht
  have pr : 0 ≤ r^N := pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) N
  have hproduct : ℓ*r^N ≤ 2^l := (_root_.mul_le_mul_of_nonneg_right hℓ pr).trans hc
  change ℓ / (2 : ℝ)^termValue stage e * r^N ≤ _
  rw [div_mul_eq_mul_div,hstage,pow_add]
  have he : (1/2 : ℝ)^(kVal+1) = 1/(2 : ℝ)^(kVal+1) := by simp only [_root_.one_div,inv_pow]
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [_root_.one_mul]
  exact (mul_le_mul_of_nonneg_right hproduct (by positivity)).trans_eq (_root_.mul_comm _ _)

/-- Any binary-length split schedule pays the disk charge using the
actual buffer horizon and an L1 bound on its selected leading value. -/
theorem split_disk_payment_of_cost (cost stage C B : PTm n) (e : Fin n → ℕ)
    (qVal hgt kVal : ℕ)
    (hcost : termValue cost e =
      2*(QuarticTaylorApproximation.magnitude qVal hgt+1)*
        (QuarticTaylorApproximation.anchor hgt+1)^
          (QuarticTaylorApproximation.terms qVal hgt (kVal+1)))
    (hstage : termValue stage e =
      kVal+1+termValue (QuarticTaylorBudgets.strictBinaryLength cost) e)
    (hlen : termValue (succ B) e = QuarticTaylorApproximation.terms qVal hgt (kVal+1))
    (hℓ : readRational (GaussianRationalL1.qL1 (lead C B)) e ≤
      2*((QuarticTaylorApproximation.magnitude qVal hgt : ℝ)+1)) :
    readRational (GaussianRationalL1.qL1 (lead C B)) e/
      (2 : ℝ)^(termValue stage e)*
        ((QuarticTaylorApproximation.anchor hgt : ℝ)+1)^(termValue (succ (degree C B)) e) ≤
      (1/2 : ℝ)^(kVal+1) := by
  have hdeg : termValue (succ (degree C B)) e ≤ QuarticTaylorApproximation.terms qVal hgt (kVal+1) := by
    have hd := (holds_le _ _ e).1 (naturalTerms_sound
      (GaussianRationalPolynomialDegree.degree_le (Γ := []) C B) e (by simp))
    rw [← hlen,eval_succ,eval_succ]
    exact Nat.succ_le_succ hd
  have hR : 1 ≤ (QuarticTaylorApproximation.anchor hgt : ℝ)+1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hℓ₀ : 0 ≤ readRational (GaussianRationalL1.qL1 (lead C B)) e := by
    rw [StandardGaussianCoefficientError.read_qL1]
    positivity
  exact (_root_.mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdeg) (by positivity)).trans
    (split_schedule_payment_of_cost cost stage e qVal hgt kVal _ hcost hstage hℓ)

/-- Combine a split disk payment with a half-budget approximant error
on the inner report disk. -/
theorem split_target_error_of_cost (cost stage S B : PTm n) (e : Fin n → ℕ)
    (qVal hgt kVal : ℕ) (hlen : ([] : List (Fm PTm n)) ⊢[PRAAx] length S ≐ succ B)
    (hs : naturalTerms.Holds (status S B ≐ one) e)
    (hcost : termValue cost e =
      2*(QuarticTaylorApproximation.magnitude qVal hgt+1)*
        (QuarticTaylorApproximation.anchor hgt+1)^
          (QuarticTaylorApproximation.terms qVal hgt (kVal+1)))
    (hstage : termValue stage e =
      kVal+1+termValue (QuarticTaylorBudgets.strictBinaryLength cost) e)
    (hterm : termValue (succ B) e = QuarticTaylorApproximation.terms qVal hgt (kVal+1))
    (hℓ : readRational (GaussianRationalL1.qL1 (lead S B)) e ≤
      2*((QuarticTaylorApproximation.magnitude qVal hgt : ℝ)+1))
    {z w fval : ℂ}
    (hz : ‖z-(QuarticTaylorApproximation.anchor hgt : ℂ)‖ ≤ QuarticTaylorApproximation.innerRadius hgt)
    (hsrc : (bufferPolynomial S e).eval (z-(QuarticTaylorApproximation.anchor hgt : ℂ)) = w)
    (happrox : ‖w-fval‖ ≤ (1/2 : ℝ)^(kVal+1)) :
    ‖(bufferPolynomial (returnedPolynomial S B stage) e).eval
        (z-(QuarticTaylorApproximation.anchor hgt : ℂ))-fval‖ ≤ (1/2 : ℝ)^kVal := by
  have he := buffer_error S B stage e hlen hs (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (hz.trans (by unfold QuarticTaylorApproximation.innerRadius; linarith only)) (by positivity)
    (split_disk_payment_of_cost cost stage S B e qVal hgt kVal hcost hstage hterm hℓ)
  rw [hsrc] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add he happrox).trans_eq (by rw [pow_succ]; ring))

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian)
open OneSidedSplitPolynomial (splitPolynomial)
open QuarticTaylorDiskProgram (translated)

theorem holds_one (u : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (u ≐ one) e ↔ termValue u e = 1 := Iff.rfl

/-- The translated returned roots evaluate at the corresponding original
query exactly as the centered split polynomial. -/
theorem translated_buffer_eval (S bound t a : PTm n) (e : Fin n → ℕ)
    (h : naturalTerms.Holds (status S bound ≐ one) e) (z : ℂ) :
    let R := translated (returnedRoots S bound t) a
    (splitPolynomial (Finset.range (termValue (length R) e))
      (fun i => readGaussian (entry R (num i)) e) (readGaussian (returnedLead S bound t) e)).eval z =
      (bufferPolynomial (returnedPolynomial S bound t) e).eval (z-(termValue a e : ℂ)) :=
  QuarticTaylorReturnedFactors.translated_split_eval _ _ _ (degree S bound) a e z
    (fun y => by
      simpa only [ComplexPhaseReading.read_qmul] using read_eq_of_value_eq e
        (eval_eq_single e h (returned_product_evaluation S bound t y Prf.hyp0)))
    (eval_eq_single e h (root_count S bound t Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianTaylorSplitCoreReading
