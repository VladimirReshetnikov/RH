import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalMesh
import IPRADerivations.Analysis.Complex.Contours.OneSidedRadiusChoice

/-! # Horizontal edges for a split polynomial

Use bounds on two disks to select a common height. The two horizontal
lines avoid all the indexed roots and satisfy a joint integral bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour

open MeasureTheory Metric Set
open OneSidedSplitPolynomial OneSidedLocalMajorant OneSidedPoleAverage
open OneSidedHorizontalMean OneSidedLeftMesh OneSidedHorizontalMesh OneSidedRadiusChoice
open scoped Interval BigOperators

/-- The bounded majorant controls the actual integral on a retained horizontal line. -/
theorem integral_phi_le_horizontalCost {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    (t : ℝ) (ht : |t-c.im| ≤ 1/2) (htop : 1 ≤ |t|) (hc : c.re = 2)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) :
    (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,t⟩‖) ≤
      horizontalCost picked α (Real.log (1600*(q : ℝ)*(j+8)^2)) η t := by
  let w := fun x : ℝ => (⟨x,t⟩ : ℂ)
  let d := Real.log (1600*(q : ℝ)*(j+8)^2)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno (x : ℝ) (i : ι) (hi : i ∈ s) : w x-α i ≠ 0 := by
    have hb := Complex.abs_im_le_norm (w x-α i)
    change |t-(α i).im| ≤ ‖w x-α i‖ at hb
    exact norm_pos_iff.1 (hη.trans_le ((hsep i hi).trans hb))
  have hone (x : ℝ) : w x-1 ≠ 0 := by
    have hb := Complex.abs_im_le_norm (w x-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at hb
    exact norm_pos_iff.1 ((zero_lt_one.trans_le htop).trans_le hb)
  have hleading := leading_ne_zero_of_eval_ne_zero
    (norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1/8).trans_le hcenter))
  have hΦ (x : ℝ) : phi s α leading δ (w x) =
      -(∑ i ∈ s, (w x-α i)⁻¹)+δ/(w x-1) := by
    rw [phi,split_logDeriv _ _ _ _ hleading (fun i hi => sub_ne_zero.1 (hno x i hi))]
  have hΦc : Continuous (fun x => ‖phi s α leading δ (w x)‖) := by
    simp_rw [hΦ]
    refine ((continuous_finsetSum s fun i hi => (hw.sub continuous_const).inv₀
      (fun x => hno x i hi)).neg.add (continuous_const.div (hw.sub continuous_const) hone)).norm
  have hmc : Continuous (fun x => leftMajorant picked α d η (w x)) :=
    (continuous_majorant picked α d hη).comp hw
  refine intervalIntegral.integral_mono_on (by norm_num) (hΦc.intervalIntegrable _ _)
    (hmc.intervalIntegrable _ _) ?_
  intro x hx
  have hd : ‖w x-c‖ ≤ 233/128 := unit_bin_distance hc hx.1 hx.2 ht
  exact phi_bounded_by_horizontal_majorant s picked α leading δ c q j hq hRlo hRhi hsub hinside houtside
    hbound hcenter hd htop hδ hη hsep

theorem reportCharge_ge_one (q j : ℕ) (hq : 0 < q) :
    1 ≤ Real.log (1600*(q : ℝ)*(j+8)^2) :=
  OneSidedRemainder.disk_log_ge_one q j hq

/-- Select the original horizontal edges directly from the two local disk inputs. -/
theorem select_horizontal_phi_from_disks {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (leading δ : ℂ) (q J : ℕ) (hq : 0 < q) (hJ : 1 ≤ J)
    (hδ : ‖δ‖ ≤ 1) (top bottom : ℂ)
    (hTopRe : top.re = 2) (hBottomRe : bottom.re = 2)
    (hTopIm : top.im = (J : ℝ)+1/2) (hBottomIm : bottom.im = -((J : ℝ)+1/2))
    (hTopBound : ∀ z ∈ sphere top (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(J+8)^2)
    (hBottomBound : ∀ z ∈ sphere bottom (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(J+8)^2)
    (hTopCenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval top‖)
    (hBottomCenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval bottom‖) :
    let η := safetyRadius s.card
    let N := horizontalDivisions s.card
    ∃ i ≤ N, let T := height J N i
      T ∈ Icc (J : ℝ) (J+1) ∧
      (∀ j ∈ s, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤
          7200*Real.log (1600*(q : ℝ)*(J+8)^2) := by
  dsimp only
  let d := Real.log (1600*(q : ℝ)*(J+8)^2)
  let N := horizontalDivisions s.card
  have hd : 1 ≤ d := reportCharge_ge_one q J hq
  obtain ⟨a,ha,p,hp,hpi,hpo⟩ := exists_root_partition s α top
  obtain ⟨b,hb,r,hr,hri,hro⟩ := exists_root_partition s α bottom
  have hA := radius_between ha
  have hB := radius_between hb
  have hpCount : (p.card : ℝ) ≤ 45*d :=
    (contour_root_caps s p ∅ α leading top q J hp (Finset.empty_subset _)
      (fun i hi => ((hpi i hi).trans hA.2).le) (by simp) hTopBound hTopCenter).1
  have hrCount : (r.card : ℝ) ≤ 45*d :=
    (contour_root_caps s r ∅ α leading bottom q J hr (Finset.empty_subset _)
      (fun i hi => ((hri i hi).trans hB.2).le) (by simp) hBottomBound hBottomCenter).1
  obtain ⟨i,hi,hT,hSep,hCost⟩ :=
    select_horizontal_height s p r α J hd hp hr hpCount hrCount
  refine ⟨i,hi,hT,hSep,?_⟩
  let T := height J N i
  have ht1 : (1 : ℝ) ≤ T := (by exact_mod_cast hJ : (1 : ℝ) ≤ J).trans hT.1
  have ht0 : 0 ≤ T := zero_le_one.trans ht1
  have htTop : |T-top.im| ≤ 1/2 := by
    rw [hTopIm]
    exact abs_le.2 ⟨by linarith [hT.1],by linarith [hT.2]⟩
  have htBottom : |-T-bottom.im| ≤ 1/2 := by
    rw [hBottomIm,show -T - -((J : ℝ)+1/2) = -(T-((J : ℝ)+1/2)) by ring,abs_neg,← hTopIm]
    exact htTop
  have htAbs : 1 ≤ |T| := by rwa [abs_of_nonneg ht0]
  have htNegAbs : 1 ≤ |-T| := by rwa [abs_neg]
  have hη := safetyRadius_pos s.card
  have hTop := integral_phi_le_horizontalCost s p α leading δ top q J hq hA.1 hA.2 hp
    (fun j hj => (hpi j hj).le) (fun j hj hn => (hpo j hj hn).le) hTopBound hTopCenter
    T htTop htAbs hTopRe hδ hη (fun j hj => (hSep j hj).1.le)
  have hBottom := integral_phi_le_horizontalCost s r α leading δ bottom q J hq hB.1 hB.2 hr
    (fun j hj => (hri j hj).le) (fun j hj hn => (hro j hj hn).le) hBottomBound hBottomCenter
    (-T) htBottom htNegAbs hBottomRe hδ hη (fun j hj => (hSep j hj).2.le)
  exact (add_le_add hTop hBottom).trans hCost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour
