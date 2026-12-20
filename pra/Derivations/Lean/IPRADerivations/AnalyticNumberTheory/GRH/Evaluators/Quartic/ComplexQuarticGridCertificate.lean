import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticCenterCertificate

/-!
# A common arithmetic stage and ordinate budget for the original grid

A known box margin of (3/D) supplies every literal guard at the same
logarithmic stage, with ordinate budget equal to the box height.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridCertificate

open ComplexQuarticBoxCover
open ComplexQuarticCenterCertificate (centerCost center_guard_of_margin)
open ComplexQuarticCauchyReading (Valid)
open ComplexQuarticTableReading (argument realArgument imaginaryArgument periodCutoff character_ne_principal)
open QuarticCharacterReading (character)

private def modelCost (m H : ℕ) : ℕ := 2*(4*m+1)*(H+5)

/-- A common stage for the finite rounding and analytic norm comparisons. -/
def centerStage (m H D : ℕ) : ℕ := (Nat.log 2 (H+(centerCost m H+modelCost m H)*D)).succ

private theorem stage_payment (m H D : ℕ) :
    H+(centerCost m H+modelCost m H)*D < 2^centerStage m H D :=
  Nat.lt_pow_succ_log_self (by decide) _

private theorem center_data (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    {i : Fin (4*scale m L H D+1)} (hi : first m L H D ≤ i.val)
    (j : Fin (2*H*scale m L H D+1)) :
    let S := scale m L H D
    Valid m i.val S j.val (H*S) S H ∧ InBox L H (argument i.val S j.val (H*S) S) := by
  dsimp only
  let S := scale m L H D
  have hS : 0 < S := scale_pos m L H D hL hD
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  let z := argument i.val S j.val (H*S) S
  have zr : z.re = (i.val : ℝ)/S := by simp [z, argument, realArgument, Complex.mul_re]
  have zi : z.im = ((j.val : ℝ)-(H : ℝ)*S)/S := by
    simp [z, argument, imaginaryArgument, Complex.mul_im, Nat.cast_mul]
  have left_le : left L ≤ z.re := by
    rw [zr, le_div_iff₀ hs, _root_.mul_comm (left L), left_index m L H D hL]
    exact_mod_cast hi
  have right_ge : z.re ≤ 4 := by
    rw [zr, div_le_iff₀ hs]
    exact_mod_cast (show i.val ≤ 4*S from Nat.le_of_lt_succ i.isLt)
  have hjs : j.val ≤ 2*H*S := Nat.le_of_lt_succ j.isLt
  have hzc : |z.im| ≤ H := by
    rw [zi, abs_le, le_div_iff₀ hs, div_le_iff₀ hs]
    have hj' : (j.val : ℝ) ≤ 2*(H : ℝ)*S := by exact_mod_cast hjs
    have j0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    constructor <;> linarith
  have hn : S ≤ 2*i.val := by
    have h := (le_div_iff₀ hs).1 (show (1/2 : ℝ) ≤ (i.val : ℝ)/S from zr ▸ (half_le_left L).trans left_le)
    have : (S : ℝ) ≤ 2*i.val := by linarith
    exact_mod_cast this
  refine ⟨⟨hm, hS, hn, hS, ?_⟩, left_le, right_ge, hzc⟩
  change (j.val-H*S)+(H*S-j.val) ≤ H*S
  have hjs' : j.val ≤ 2*(H*S) := by simpa only [Nat.mul_assoc] using hjs
  omega

/-- The same explicit stage certifies all original rational grid centers
when the continued quartic L-function has the supplied margin. -/
theorem certified_grid_of_margin (m L H D : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D)
    (h : ∀ z, InBox L H z → (3 : ℝ)/D ≤ ‖(character m hm).LFunction z‖) :
    GridCertified m L H D (fun _ _ => centerStage m H D) (fun _ _ => H) := by
  intro i j hi
  let S := scale m L H D
  let t := centerStage m H D
  have ⟨hv, hz⟩ := center_data m L H D hm hL hD hi j
  have pay := stage_payment m H D
  have hbudget : centerCost m H*D ≤ 2^t := by
    have c := Nat.le_add_right (centerCost m H) (modelCost m H)
    exact (Nat.mul_le_mul_right D c).trans (Nat.le_trans (Nat.le_add_left _ _) pay.le)
  have hmodel : modelCost m H*D ≤ 2^t := by
    have c := Nat.le_add_left (modelCost m H) (centerCost m H)
    exact (Nat.mul_le_mul_right D c).trans (Nat.le_trans (Nat.le_add_left _ _) pay.le)
  have hcut : H ≤ periodCutoff (4*m+1) t := by
    have hpow : H ≤ 2^t := (Nat.le_add_right H _).trans pay.le
    have hq : 0 < 4*m+1 := by omega
    have hp : 0 < 2^t := by positivity
    unfold periodCutoff
    rw [pow_two]
    exact hpow.trans ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_left _ hq))
  have he : 2*(4*m+1 : ℕ)*((H : ℝ)+4+1)*(D : ℝ) ≤ (2 : ℝ)^t := by
    rw [show (H : ℝ)+4+1 = H+5 by ring]
    exact_mod_cast hmodel
  exact center_guard_of_margin t m i.val S j.val (H*S) S H D ((H : ℝ)+4)
    hv hD (box_norm hz) hcut hbudget he (h _ hz)

/-- The scheduled certificates exist in the standard model exactly when the
continued quartic L-function has no zeros on the original closed box. -/
theorem exists_certified_grid_iff_zero_free (m L H : ℕ) (hm : Nat.Prime (4*m+1)) (hL : 0 < L) :
    (∃ D, 0 < D ∧ GridCertified m L H D (fun _ _ => centerStage m H D) (fun _ _ => H)) ↔
      ∀ z, InBox L H z → (character m hm).LFunction z ≠ 0 := by
  constructor
  · rintro ⟨D, hD, hc⟩ z hz
    exact (LFunction_box_margin m L H D hm hL hD hc hz).2
  · intro h
    have hf := (DirichletCharacter.differentiable_LFunction (character_ne_principal m hm)).continuous
    obtain ⟨D, hD, lower⟩ := exists_scaled_margin (by norm_num : (0 : ℝ) < 3) hf h
    exact ⟨D, hD, certified_grid_of_margin m L H D hm hL hD lower⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ComplexQuarticGridCertificate
