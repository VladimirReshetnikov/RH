import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalMean
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.OneSidedLeftMesh

/-!
# One rational height for the two horizontal sides

Affinely map the unit interval of heights onto the left-side mesh window.
The mesh's exclusion step treats each root twice, once for each sign.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMesh

open MeasureTheory Set OneSidedPoleAverage OneSidedHorizontalMean OneSidedLeftMesh
open scoped Interval BigOperators NNReal

private theorem continuous_horizontal_line (t : ℝ) :
    Continuous (fun x : ℝ => (⟨x,t⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem truncatedPole_vertical_change (a : ℂ) {η : ℝ} (hη : 0 < η) (x t u : ℝ) :
    |truncatedPole a η ⟨x,t⟩ - truncatedPole a η ⟨x,u⟩| ≤ |t-u|/η^2 := by
  have hz : (⟨x,t⟩ : ℂ)-(⟨x,u⟩ : ℂ) = ((t-u : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simpa only [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using
    truncatedPole_dist_le a hη ⟨x,t⟩ ⟨x,u⟩

theorem horizontalCost_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (d : ℝ) {η : ℝ}
    (hη : 0 < η) (t u : ℝ) :
    |horizontalCost roots α d η t-horizontalCost roots α d η u| ≤
      ((7/4)*(roots.card : ℝ)/η^2)*|t-u| := by
  have hc (s : ℝ) : IntervalIntegrable (fun x : ℝ => leftMajorant roots α d η ⟨x,s⟩)
      (volume : Measure ℝ) (1/4) 2 :=
    ((continuous_majorant roots α d hη).comp (continuous_horizontal_line s)).intervalIntegrable _ _
  rw [horizontalCost, horizontalCost, ← intervalIntegral.integral_sub (hc t) (hc u), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (roots.card : ℝ)/η^2*|t-u|)
    (a := (1/4 : ℝ)) (b := 2) fun x _ => by
    simp only [leftMajorant, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => |t-u|/η^2) fun i _ => by
      rw [Real.norm_eq_abs]; exact truncatedPole_vertical_change (α i) hη x t u).trans_eq (by simp [nsmul_eq_mul]; ring))).trans_eq
    (by norm_num; ring)

theorem continuous_horizontalCost {ι : Type*} (roots : Finset ι) (α : ι → ℂ)
    (d : ℝ) {η : ℝ} (hη : 0 < η) : Continuous (horizontalCost roots α d η) :=
  ((lipschitzWith_iff_dist_le_mul (K := ⟨(7/4)*(roots.card : ℝ)/η^2, by positivity⟩)).2 fun x y => by
    rw [Real.dist_eq, Real.dist_eq]; exact horizontalCost_change roots α d hη x y).continuous

/-- The unit-window mesh needs only this many subdivisions for the
two horizontal costs. -/
def horizontalDivisions (n : ℕ) : ℕ := 1024^2*(n+1)^3

/-- Height of a point of the unit-window mesh. -/
noncomputable def height (u : ℝ) (N i : ℕ) : ℝ := u+(i : ℝ)/(N : ℝ)

theorem height_mem (u : ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    height u N i ∈ Icc u (u+1) := by
  unfold height
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add_right ((div_le_one (by exact_mod_cast hN)).2 (by exact_mod_cast hi)) u⟩

theorem height_eq_nat_ratio (u : ℕ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    height u N i = ((u*N+i : ℕ) : ℝ)/(N : ℝ) := by
  unfold height; push_cast; field_simp [(Nat.cast_ne_zero.mpr hN.ne')]

/-- The original horizontal selector retains the explicit rounding
allowance, leaving a reserve below the published budget. -/
theorem select_horizontal_height_with_slack {ι : Type*} (all top bottom : Finset ι) (α : ι → ℂ)
    (u : ℝ) {d : ℝ} (hd : 1 ≤ d) (hTop : top ⊆ all) (hBottom : bottom ⊆ all)
    (hTopCount : (top.card : ℝ) ≤ 45*d) (hBottomCount : (bottom.card : ℝ) ≤ 45*d) :
    let η := safetyRadius all.card
    let N := horizontalDivisions all.card
    ∃ i ≤ N, let T := height u N i
      T ∈ Icc u (u+1) ∧
      (∀ j ∈ all, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      horizontalCost top α d η T + horizontalCost bottom α d η (-T) ≤ 6304*d := by
  intro η N
  let n := all.card; let A := horizontalCost top α d η; let B := horizontalCost bottom α d η
  let F := fun t : ℝ => A t+B (-t); let shift := u-2; let f := fun c : ℝ => F (8*c+shift)
  let S := (Finset.univ : Finset Bool) ×ˢ all
  let g := fun p : Bool × ι => if p.1 then (α p.2).im else -(α p.2).im
  let β := fun p : Bool × ι => (⟨(g p-shift)/8,0⟩ : ℂ)
  let C := 28*(n : ℝ)/η^2
  have hη : 0 < η := safetyRadius_pos n
  have hN : 0 < N := by unfold N horizontalDivisions; positivity
  have hcard : S.card = 2*n := by simp [S, n]
  have hA := continuous_horizontalCost top α d hη
  have hB := continuous_horizontalCost bottom α d hη
  have hfi : IntegrableOn f window :=
    ((hA.add (hB.comp continuous_neg)).comp ((continuous_const.mul continuous_id).add continuous_const)).continuousOn.integrableOn_compact isCompact_Icc
  have hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f := Filter.Eventually.of_forall fun _ =>
    add_nonneg (horizontalCost_nonneg top α (by linarith) _) (horizontalCost_nonneg bottom α (by linarith) _)
  have hmean : 8*(∫ c in window, f c) ≤ 3600*d := by
    have hmB := horizontal_mean bottom α (-u-1) hd hη hBottomCount
    rw [show -u-1+1 = -u by ring] at hmB
    have hm : (∫ t : ℝ in u..(u+1), F t) ≤ 3600*d := by
      have hBi : IntervalIntegrable (fun t => B (-t)) volume u (u+1) := (hB.comp continuous_neg).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hA.intervalIntegrable _ _) hBi,
        show (∫ t : ℝ in u..(u+1), B (-t)) = ∫ t : ℝ in (-u-1)..(-u), B t by
          simpa only [neg_add, sub_eq_add_neg] using intervalIntegral.integral_comp_neg B (a := u) (b := u+1)]
      exact (add_le_add (horizontal_mean top α u hd hη hTopCount).le hmB.le).trans_eq (by ring)
    have hchange := intervalIntegral.integral_comp_mul_add (a := (1/4 : ℝ)) (b := 3/8) F (c := 8) (by norm_num) shift
    change (∫ c : ℝ in (1/4)..(3/8), f c) = _ at hchange
    rw [show 8*(1/4 : ℝ)+shift = u by dsimp [shift]; ring, show 8*(3/8 : ℝ)+shift = u+1 by dsimp [shift]; ring] at hchange
    rw [window, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), hchange]
    simpa using hm
  have hlip : ∀ x ∈ window, ∀ y ∈ window, |f x-f y| ≤ C*|x-y| := by
    intro x _ y _
    let t := 8*x+shift; let u' := 8*y+shift
    have hB' := horizontalCost_change bottom α d hη (-t) (-u')
    rw [show -t - -u' = -(t-u') by ring, abs_neg] at hB'
    rw [show f x-f y = (A t-A u')+(B (-t)-B (-u')) by dsimp [f, F, t, u']; ring]
    refine ((abs_add_le _ _).trans (add_le_add (horizontalCost_change top α d hη t u') hB')).trans ?_
    rw [(show |t-u'| = 8*|x-y| by rw [show t-u' = 8*(x-y) by dsimp [t, u']; ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)])]
    calc
      _ = ((top.card : ℝ)+(bottom.card : ℝ))*(14*|x-y|/η^2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hTop))
        (Nat.cast_le (α := ℝ).2 (Finset.card_le_card hBottom))) (by positivity)).trans_eq (by dsimp [C, n]; ring)
  have hsep : 1/(8*(N : ℝ)) ≤ safetyRadius S.card := by
    have hn₀ : 0 ≤ (n : ℝ) := by positivity
    rw [hcard, safetyRadius, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simp [N, horizontalDivisions]
    nlinarith only [hn₀, sq_nonneg (n : ℝ), pow_nonneg hn₀ 3]
  have hpay : C*(1/(8*(N : ℝ))) ≤ 7/2 := by
    rw [show C*(1/(8*(N : ℝ))) = 7*(n : ℝ)/(2*((n : ℝ)+1)) by dsimp [C, η, safetyRadius, N, horizontalDivisions]; push_cast; field_simp; ring]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨i, hi, hs, hf⟩ :=
    low_cost_abscissa_with_error S β f (show 0 ≤ 3600*d by linarith) (show 0 ≤ C by dsimp [C]; positivity)
      hfi hf0 hmean hlip hN hsep
  have hr : 8*abscissa N i+shift = height u N i := by dsimp [abscissa, height, shift]; field_simp; ring
  refine ⟨i, hi, height_mem u hN hi, ?_, by change F (height u N i) ≤ 6304*d; rw [← hr]; change f (abscissa N i) ≤ _; linarith⟩
  have hη' : η ≤ 8*safetyRadius S.card := by
    rw [hcard]; dsimp [η, safetyRadius]; rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdist (p : Bool × ι) (hp : p ∈ S) : η < |height u N i-g p| := by
    have h := hη'.trans_lt (mul_lt_mul_of_pos_left (hs p hp) (by norm_num : (0:ℝ)<8))
    rwa [show height u N i-g p = 8*(abscissa N i-(β p).re) by rw [← hr]; dsimp [β]; ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ)<8)]
  intro j hj
  refine ⟨by simpa [g] using hdist (true, j) (by simp [S, hj]), ?_⟩
  have hf' := hdist (false, j) (by simp [S, hj])
  change η < |height u N i-(-(α j).im)| at hf'
  rwa [show height u N i-(-(α j).im) = -(-height u N i-(α j).im) by ring, abs_neg] at hf'

/-- A common rational mesh height for the two horizontal end strips, with
clearance from every root on both sides and the total cost below (8000d). -/
theorem select_horizontal_height {ι : Type*} (all top bottom : Finset ι) (α : ι → ℂ)
    (u : ℝ) {d : ℝ} (hd : 1 ≤ d) (hTop : top ⊆ all) (hBottom : bottom ⊆ all)
    (hTopCount : (top.card : ℝ) ≤ 45*d) (hBottomCount : (bottom.card : ℝ) ≤ 45*d) :
    let η := safetyRadius all.card
    let N := horizontalDivisions all.card
    ∃ i ≤ N, let T := height u N i
      T ∈ Icc u (u+1) ∧
      (∀ j ∈ all, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      horizontalCost top α d η T + horizontalCost bottom α d η (-T) ≤ 7200*d := by
  obtain ⟨i,hi,hT,hsep,hc⟩ :=
    select_horizontal_height_with_slack all top bottom α u hd hTop hBottom hTopCount hBottomCount
  exact ⟨i,hi,hT,hsep,hc.trans (by linarith)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMesh
