import IPRADerivations.Analysis.Integration.CompactGrids.ContinuousMargin
import IPRADerivations.Analysis.Complex.SplitPolynomialPerturbation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourPoleQuadrature
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianDistance

/-! # Continuous margin from the literal right-strip mesh theorems -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin

open Set

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (holds_le eval_two eval_mul)
open LeanProofs.IPRA.Foundations.StandardNumeralEvaluation (eval_one)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (read_evaluate bufferPolynomial eval_numeral)
open StandardGaussianDistance (lower_sound)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedRightContourKernelReading (ordinate read_centered_right_point)
open OneSidedPerronInversion (eulerPoint continuous_eulerPoint eulerPoint_re eulerPoint_im)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem continuous_eval (P : Polynomial ℂ) (a : ℂ) :
    Continuous (fun t : ℝ => ‖P.eval (eulerPoint t - a)‖) :=
  (P.continuous.comp (continuous_eulerPoint.sub continuous_const)).norm

/-- The successful returned split is a single fixed polynomial
independent of mesh denominator. Its exact object lower bounds give
the same standard-model margin everywhere on the right segment. -/
theorem split_continuous_margin (q ordinal J k H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let P := bufferPolynomial (buffer q ordinal J k) e
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    ∀ t ∈ Icc (-(termValue H e : ℝ)) (termValue H e), (1/8 : ℝ) ≤ ‖P.eval (eulerPoint t-a)‖ := by
  intro P a
  let f := fun t => ‖P.eval (eulerPoint t-a)‖
  apply lower_of_mesh (termValue H e) f (continuous_eval P a)
  intro S j hS hj
  let d : PTm n := num S; let r : PTm n := num j
  let Δ := le one d :: le r (two*(d*H)) :: Γ
  have dpos : 0 < termValue d e := by simpa only [d,eval_numeral] using hS
  have hval : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hmem; simp only [Δ,List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hm
    · exact (holds_le _ _ e).2 dpos
    · exact (holds_le _ _ e).2 (by simpa only [r,d,eval_mul,eval_two,eval_numeral] using hj)
    · exact valid _ hm
  have lower := lower_sound e hval (Common.one_le_succ (Γ := Δ) (num 7))
    (RetainedTaylorRightStripSplitMargin.split_lower q ordinal J k d H (two*d) r
      hq.wk.wk ho.wk.wk Prf.hyp0 (le_refl _) (le_of_eq_add (d := two*d) (by ipra_ring))
      Prf.hyp0.wk hH.wk.wk hk.wk.wk hs.wk.wk)
  have vertex :
      readGaussian (centeredVertex J d H (two*d) r) e = eulerPoint ((j : ℝ)/S-termValue H e)-a := by
    simpa only [ordinate,d,r,a,eval_numeral] using read_centered_right_point J d H r e dpos
  change (termValue (one : PTm n) e : ℝ) / termValue (num 8 : PTm n) e ≤ _ at lower
  simpa only [RetainedTaylorRightStripSplitMargin.value,read_evaluate,vertex,eval_numeral,
    eval_one,Nat.cast_one,Nat.cast_ofNat,P,f] using lower

open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussianFiniteFolds (naturalPoint read_naturalPoint read_eq_of_value_eq)
open OneSidedSplitPolynomial (splitPolynomial eval_splitPolynomial)
open QuarticTaylorReturnedFactors (polynomial_eq_of_nat_evaluation read_product)
open NonprincipalExponentTaylorSplit (roots leading)
open scoped BigOperators

private theorem read_object_eq (u v : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] u ≐ v) :
    readGaussian u e = readGaussian v e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (u ≐ v) h e valid)

/-- The returned coefficient buffer has precisely the returned, centered
root occurrences and the returned leading coefficient. -/
theorem split_buffer_factors (q ordinal J k : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    bufferPolynomial (buffer q ordinal J k) e =
      splitPolynomial (Finset.range (termValue (length R) e))
        (fun i => readGaussian (entry R (num i)) e) (readGaussian (leading (sndT T) q (fstT T) J k) e) := by
  intro T R
  apply polynomial_eq_of_nat_evaluation
  intro j
  have read := read_object_eq
    (GaussianRationalHorner.evaluate (buffer q ordinal J k) (naturalPoint (num j : PTm n)))
    (GaussianRationalHorner.qmul (leading (sndT T) q (fstT T) J k)
      (GaussianRationalReconstruction.product R (length R) (naturalPoint (num j : PTm n)))) e valid
    (RetainedTaylorRightEdgeSplitMargin.root_product_at q ordinal J k _ hs)
  rw [read_evaluate, ComplexPhaseReading.read_qmul, read_product] at read
  rw [eval_splitPolynomial]
  simpa only [read_naturalPoint, eval_numeral] using read

/-- Continuous clearance for the actual returned root list at Re = 2.
One explicit cap suffices for the lead and every root factor, uniformly
over the original rational right-contour window. -/
theorem split_root_clearance (q ordinal J k H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
    let b := readGaussian (leading (sndT T) q (fstT T) J k) e
    let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
    ∀ t ∈ Icc (-(termValue H e : ℝ)) (termValue H e), ∀ i ∈ ids,
      1/(8*M^(ids.card+1)) ≤ ‖eulerPoint t-α i‖ := by
  intro T R ids a α b M t ht i hi
  have hsum : 0 ≤ ∑ j ∈ ids, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : ‖b‖ ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) (termValue H e)]
  have hM : 1 ≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) (termValue H e), norm_nonneg b]
  have hz : ‖eulerPoint t‖ ≤ 2+termValue H e := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [eulerPoint_re, eulerPoint_im, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact _root_.add_le_add le_rfl (abs_le.mpr ht)
  have cap (j : ℕ) (hj : j ∈ ids) : ‖eulerPoint t-α j‖ ≤ M := by
    dsimp only [M]
    linarith [norm_sub_le (eulerPoint t) (α j),
      Finset.single_le_sum (f := fun l => ‖α l‖) (fun l _ => norm_nonneg _) hj, norm_nonneg b]
  have lower := split_continuous_margin q ordinal J k H e valid hq ho hH hk hs t ht
  rw [split_buffer_factors q ordinal J k e valid hs, eval_splitPolynomial] at lower
  change (1/8 : ℝ) ≤ ‖b*(∏ j ∈ ids, ((eulerPoint t-(a : ℂ))-readGaussian (entry R (num j)) e))‖ at lower
  simp_rw [show ∀ j, eulerPoint t-(a : ℂ)-readGaussian (entry R (num j)) e = eulerPoint t-α j from
    fun j => by dsimp only [α]; rw [_root_.sub_sub, _root_.add_comm (a : ℂ)]] at lower
  exact individual_of_product_margin ids b (eulerPoint t) α M hM hb cap lower i hi

open RetainedRightContourPoleQuadrature (poleSum sampled_window_poles_error)
open RetainedRightContourQuadrature (sampledWindow)
open OneSidedHorizontalError (smoothingKernel)
open scoped Interval

/-- The standard right-contour quadrature bound for the entire returned
root list on the original window. The split and stage premises already
pay the continuous clearance required by the root sum. -/
theorem split_root_quadrature (p y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let a := QuarticTaylorApproximation.anchor (termValue J e)
    let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
    let b := readGaussian (leading (sndT T) q (fstT T) J k) e
    let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
    let η := 1/(8*M^(ids.card+1))
    let s := termValue S e
    let u := termValue U e
    let height := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let B := (ids.card : ℝ)/η
    let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
      (Y : ℝ)^2*((ids.card : ℝ)/η^2)
    let g := poleSum ids α
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    ‖(∫ t in -height..height, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  intro T R ids a α b M η
  have hheight : (termValue U e : ℝ)/termValue S e ≤ termValue H e :=
    (div_le_iff₀ (by exact_mod_cast hS)).2 (by rw [_root_.mul_comm]; exact_mod_cast hU)
  have hclear : ∀ t ∈ Icc (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e),
      ∀ i ∈ ids, η ≤ ‖eulerPoint t-α i‖ := by
    intro t ht
    rw [neg_div] at ht
    exact split_root_clearance q ordinal J k H e valid hq ho hH hk hs t
      ⟨(neg_le_neg hheight).trans ht.1, ht.2.trans hheight⟩
  clear_value ids α b
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ j ∈ ids, ‖α j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    unfold M
    positivity
  have hη : 0 < η := by
    unfold η
    positivity
  clear_value η
  exact sampled_window_poles_error p y h S H U e ids α η hy hh hS hU hη hclear

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin
