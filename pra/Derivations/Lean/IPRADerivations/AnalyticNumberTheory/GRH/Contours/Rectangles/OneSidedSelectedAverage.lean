import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSignedAverage

/-!
# Evaluate the selected contour bound on the exact Euler line
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedAverage

open Complex MeasureTheory Set
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open OneSidedRectangleIntegral (rectIntegral)
open OneSidedSplitPolynomial (splitPolynomial)
open OneSidedRectangleResidues (crossed)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedEulerLine (norm_neg_logDeriv_LFunction_le_two split_horizontal_with_euler_tails)
open QuarticTaylorContour (leading_ne_zero_of_eval_ne_zero im_ne_of_safetyRadius)
open QuarticTaylorContourResidues (smoothingKernel_right split_report_signed_residues)
open OneSidedLeftMesh (safetyRadius)
open OneSidedLocalMajorant (phi)
open OneSidedPrimeAverage (finitePrimePowerStep euler_smoothed_stepAverage_exact integrable_euler_smoothingKernel)
open OneSidedSignedAverage (signed_integral_budget)
open scoped Interval BigOperators

private theorem eulerPoint_eq (t : ℝ) : eulerPoint t = ⟨2,t⟩ :=
  Complex.ext (eulerPoint_re t) (eulerPoint_im t)

/-- Combine the signed and numerical contour inputs for the selected
rectangle with the exact prime-power average. -/
theorem selected_smoothed_average_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ) (hlead : lead ≠ 0)
    (y Y : ℕ) (h : ℝ) (hy : 1 ≤ y) (hyY : y ≤ Y) (hh' : 1 ≤ h)
    {J c T : ℝ} (hJ : 1 ≤ J) (hT : J ≤ T) (hclo : 1/4 ≤ c) (hc₂ : c ≤ 2)
    (hheight : 10^6*((q : ℝ)+20)^2*((Y : ℝ)+1)^3 ≤ J)
    (hsep : ∀ i ∈ ids, T ≠ (α i).im ∧ -T ≠ (α i).im)
    (hn : (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,T⟩‖)+
      (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,-T⟩‖) ≤
        7200*Real.log (1600*(q : ℝ)*(J+8)^2))
    (hrightP : ∀ t : ℝ, |t| ≤ T → (splitPolynomial ids α lead).eval ⟨2,t⟩ ≠ 0) :
    let F := χ.LFunction
    let K := smoothingKernel y Y h
    let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
    let g := fun z : ℂ => phi ids α lead 0 z*K z
    let res := ∑ i ∈ crossed ids α c 2 (-T) T, K (α i)
    rectIntegral g c 2 (-T) T = -((2 : ℂ)*Real.pi*I)*res →
    ‖∫ t in -T..T, g (eulerPoint t)-f t‖ < 1 →
    ‖(∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ)‖ ≤
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖)+
        (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*K ⟨c,t⟩‖ + 2)/(2*Real.pi) := by
  let P := splitPolynomial ids α lead
  let F := χ.LFunction
  let K := smoothingKernel y Y h
  let f := fun t : ℝ => K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))
  let g := fun z : ℂ => phi ids α lead 0 z*K z
  let res := ∑ i ∈ crossed ids α c 2 (-T) T, K (α i)
  intro F₀ K₀ f₀ g₀ res₀ hsign hrerr
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyY' : (y : ℝ) ≤ Y := by exact_mod_cast hyY
  have hy₀ : (0 : ℝ) < y := zero_lt_one.trans_le hy'
  have hY₀ : (0 : ℝ) < Y := hy₀.trans_le hyY'
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh'
  have hT₀ : 0 ≤ T := (_root_.zero_le_one.trans hJ).trans hT
  have heuler : Continuous eulerPoint := by unfold eulerPoint; fun_prop
  have hKc : Continuous (fun t : ℝ => K (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (smoothingKernel_right y Y h hy₀ hY₀ hh₀).continuousOn.comp
      heuler.continuousOn (fun t _ => by simp)
  have hFc : Continuous (fun t : ℝ => -deriv F (eulerPoint t)/F (eulerPoint t)) := by
    rw [← continuousOn_univ]
    exact (DirichletCharacter.continuousOn_neg_logDeriv_LFunction_of_nontriv hχ).comp
      heuler.continuousOn (fun t _ => χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp))
  have hfi : Integrable f := by
    have hKi := integrable_euler_smoothingKernel hy₀ hY₀ hh₀
    refine (hKi.norm.mul_const 2).mono' (hKc.mul hFc).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => by
      change ‖K (eulerPoint t)*(-deriv F (eulerPoint t)/F (eulerPoint t))‖ ≤ ‖K (eulerPoint t)‖*2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_neg_logDeriv_LFunction_le_two χ (eulerPoint_re t)) (norm_nonneg _)
  have hgi : IntervalIntegrable (fun t : ℝ => g (eulerPoint t)) volume (-T) T := by
    have hden : ∀ t ∈ Icc (-T) T, P.eval (eulerPoint t) ≠ 0 := fun t ht => by
      rw [eulerPoint_eq]
      exact hrightP t (abs_le.2 ht)
    have hcont : ContinuousOn (fun t : ℝ =>
        (-(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t))*K (eulerPoint t)) (Icc (-T) T) :=
      (((P.derivative.continuous.comp heuler).neg.continuousOn.div
        (P.continuous.comp heuler).continuousOn hden).mul hKc.continuousOn)
    apply ContinuousOn.intervalIntegrable_of_Icc (neg_le_self hT₀)
    apply hcont.congr
    intro t _
    change phi ids α lead 0 (eulerPoint t)*K (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t)*K (eulerPoint t)
    rw [phi,zero_div,AddZeroClass.add_zero,logDeriv_apply]
    change -(deriv (fun z => P.eval z) (eulerPoint t)/P.eval (eulerPoint t))*K (eulerPoint t) =
      -(P.derivative.eval (eulerPoint t))/P.eval (eulerPoint t)*K (eulerPoint t)
    rw [Polynomial.deriv, neg_div]
  have hoth :
      ‖∫ x : ℝ in c..2, g ⟨x,T⟩‖+‖∫ x : ℝ in c..2, g ⟨x,-T⟩‖+
      ‖∫ t : ℝ in Ioi T, f t‖+‖∫ t : ℝ in Ioi T, f (-t)‖ < 1 := by
    simpa only [g,f,F,K,eulerPoint_eq,_root_.mul_comm] using
      split_horizontal_with_euler_tails χ hχ ids α lead hlead hJ hT hy' hyY' hh'
        hclo hc₂ hheight hsep hn
  have hnorm := signed_integral_budget hfi hgi hsign hrerr hoth
  have hav :
      (∫ t : ℝ, f t)/((2*Real.pi : ℝ) : ℂ) =
        (∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(h : ℂ) :=
    euler_smoothed_stepAverage_exact χ y Y hy hyY hh₀
  rw [hav] at hnorm
  have hres : ‖res‖ ≤ ∑ i ∈ crossed ids α c 2 (-T) T, ‖K (α i)‖ := norm_sum_le _ _
  exact hnorm.trans (_root_.add_le_add hres le_rfl)

/-- Assemble the signed residue identity, right-edge error, and contour bounds
into the smoothed prime-power average on a selected rectangle. -/
theorem selected_smoothed_average_of_contour {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (ids : Finset ℕ) (α : ℕ → ℂ) (lead : ℂ)
    (y Y H : ℕ) (hy : 1 ≤ y) (hH : 1 ≤ H) (hY : Y = y+H)
    {J : ℕ} {c T : ℝ} (hJ : 1 ≤ J) (hc' : c ∈ Icc (1/4 : ℝ) (3/8))
    (hT : T ∈ Icc (J : ℝ) ((J : ℝ)+1))
    (hheight : 10^6*((q : ℝ)+20)^2*((Y : ℝ)+1)^3 ≤ (J : ℝ))
    (hhs : ∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧ safetyRadius ids.card < |-T-(α i).im|)
    (hleft : ∀ t : ℝ, (splitPolynomial ids α lead).eval ⟨c,t⟩ ≠ 0)
    (hhoriz : ∀ x : ℝ, (splitPolynomial ids α lead).eval ⟨x,T⟩ ≠ 0 ∧
      (splitPolynomial ids α lead).eval ⟨x,-T⟩ ≠ 0)
    (hrightP : ∀ t : ℝ, |t| ≤ T → (splitPolynomial ids α lead).eval ⟨2,t⟩ ≠ 0)
    (hn : (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,T⟩‖)+
      (∫ x : ℝ in (1/4)..2, ‖phi ids α lead 0 ⟨x,-T⟩‖) ≤
        7200*Real.log (1600*(q : ℝ)*((J : ℝ)+8)^2))
    (hrerr : (0 : ℝ) < y → (0 : ℝ) < H → (Y : ℝ) = (y : ℝ)+(H : ℝ) → 0 ≤ T →
      ‖∫ t in -T..T, (phi ids α lead 0 (eulerPoint t)+
        deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t))*
          smoothingKernel y Y H (eulerPoint t)‖ < 1) :
    ‖(∫ v : ℝ in (y : ℝ)..(Y : ℝ), finitePrimePowerStep χ Y v)/(H : ℂ)‖ ≤
      (∑ i ∈ crossed ids α c 2 (-T) T, ‖smoothingKernel y Y H (α i)‖)+
        (‖∫ t in -T..T, phi ids α lead 0 ⟨c,t⟩*smoothingKernel y Y H ⟨c,t⟩‖ + 2)/(2*Real.pi) := by
  have hyY : y ≤ Y := by omega
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hh' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hY' : (Y : ℝ) = (y : ℝ)+(H : ℝ) := by exact_mod_cast hY
  have hy₀ : (0 : ℝ) < y := zero_lt_one.trans_le hy'
  have hY₀ : (0 : ℝ) < Y := hy₀.trans_le (by exact_mod_cast hyY)
  have hh₀ : (0 : ℝ) < H := zero_lt_one.trans_le hh'
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hT₀ : 0 ≤ T := zero_le_one.trans (hJ'.trans hT.1)
  have hc₂ : c ≤ 2 := by linarith [hc'.2]
  have hlead : lead ≠ 0 := leading_ne_zero_of_eval_ne_zero (hleft 0)
  have hsign := split_report_signed_residues ids α lead hc' hT₀ hy₀ hY₀ hh₀ hleft hhoriz hrightP
  have hrerr' : ‖∫ t in -T..T,
      phi ids α lead 0 (eulerPoint t)*smoothingKernel y Y H (eulerPoint t) -
        smoothingKernel y Y H (eulerPoint t)*(-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t))‖ < 1 := by
    have hp (t : ℝ) :
        phi ids α lead 0 (eulerPoint t)*smoothingKernel y Y H (eulerPoint t) -
          smoothingKernel y Y H (eulerPoint t)*(-deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t)) =
        (phi ids α lead 0 (eulerPoint t)+deriv χ.LFunction (eulerPoint t)/χ.LFunction (eulerPoint t))*
          smoothingKernel y Y H (eulerPoint t) := by
      simp only [div_eq_mul_inv]; ring
    simp_rw [hp]
    exact hrerr hy₀ hh₀ hY' hT₀
  exact selected_smoothed_average_bound χ hχ ids α lead hlead y Y H
    hy hyY hh' hJ' hT.1 hc'.1 hc₂ hheight (im_ne_of_safetyRadius hhs) hn hrightP hsign hrerr'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedSelectedAverage
