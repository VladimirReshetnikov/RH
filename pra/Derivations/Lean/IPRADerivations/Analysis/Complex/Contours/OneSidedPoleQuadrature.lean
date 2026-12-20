import IPRADerivations.Analysis.Complex.Contours.OneSidedHeightBins
import IPRADerivations.Analysis.Complex.Contours.OneSidedHorizontalMean
import IPRADerivations.Analysis.Complex.Contours.OneSidedLeftMesh
import IPRADerivations.Analysis.Integration.Quadrature.EqualMesh

/-! # Equal-mesh quadrature of a truncated pole majorant

Horizontal rows start at real part `1/4`. Both signs of a vertical unit
bin use increasing absolute height, so the lower row runs downwards.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open QuarticTaylorContour (bottom)
open Set

namespace RetainedLeftPoleGridReading

noncomputable def ordinate (j Q i : ℕ) (top : Bool) : ℝ :=
  let t := (j : ℝ)+(i : ℝ)/Q
  if top then t else -t

/-- Upper nodes start from the lower endpoint. Lower nodes start from
the upper endpoint and run in the opposite direction. -/
theorem ordinate_eq_bin_endpoint (j Q i : ℕ) (top : Bool) :
    ordinate j Q i top =
      if top then bottom (j,top)+(i : ℝ)/Q else (bottom (j,top)+1)-(i : ℝ)/Q := by
  cases top <;> simp only [ordinate, bottom, Bool.false_eq_true, ite_false, ite_true]
  · ring

theorem ordinate_mem_bin (j Q i : ℕ) (top : Bool) (hQ : 0 < Q) (hi : i ≤ Q) :
    ordinate j Q i top ∈ Icc (bottom (j,top)) (bottom (j,top)+1) := by
  have Qpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi1 : (i : ℝ) ≤ Q := Nat.cast_le.mpr hi
  have nonnegative : 0 ≤ (i : ℝ)/Q := div_nonneg hi0 Qpos.le
  have atMostOne : (i : ℝ)/Q ≤ 1 := by simpa using (div_le_iff₀ Qpos).2 (by simpa using hi1)
  rw [ordinate_eq_bin_endpoint]
  cases top <;> simp only [Bool.false_eq_true, ite_false, ite_true, mem_Icc] <;> constructor <;> linarith

/-- The two extremal sample indices read back as the actual bin endpoints. -/
theorem ordinate_endpoints (j Q : ℕ) (top : Bool) (hQ : 0 < Q) :
    (ordinate j Q 0 top = if top then bottom (j,top) else bottom (j,top)+1) ∧
      (ordinate j Q Q top = if top then bottom (j,top)+1 else bottom (j,top)) := by
  have hQr : (Q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hQ : (0 : ℝ) < Q).ne'
  rw [ordinate_eq_bin_endpoint, ordinate_eq_bin_endpoint]
  cases top <;> simp [hQr]

end RetainedLeftPoleGridReading

namespace OneSidedPoleQuadrature

open LeanProofs.IPRA.Analysis.EqualMesh (real_error)
open OneSidedHorizontalMean (horizontalCost)
open OneSidedLeftMesh (binCost)
open OneSidedPoleAverage
open RetainedLeftPoleGridReading (ordinate)
open scoped Interval BigOperators

theorem horizontal_majorant_mesh {ι : Type*} (P : Finset ι) (α : ι → ℂ)
    (d η t : ℝ) (hη : 0 < η) (Q : ℕ) (hQ : 0 < Q) :
    let δ : ℝ := 7/(4*(Q : ℝ))
    |horizontalCost P α d η t -
      δ*∑ i ∈ Finset.range Q, leftMajorant P α d η ⟨1/4+(i : ℝ)*δ,t⟩| ≤
      (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 := by
  intro δ
  let F := fun x : ℝ => leftMajorant P α d η ⟨x,t⟩
  have qpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have positive : 0 ≤ δ := by dsimp only [δ]; positivity
  have endpoint : (1/4 : ℝ)+(Q : ℝ)*δ = 2 := by
    dsimp only [δ]
    field_simp [qpos.ne']; norm_num
  exact real_error F (1/4) 2 δ ((P.card : ℝ)/η^2) Q positive endpoint (by positivity)
    (leftMajorant_horizontal_change P α d hη t)

theorem bin_mesh_error {ι : Type*} (P : Finset ι) (α : ι → ℂ) (d η x : ℝ)
    (j Q : ℕ) (top : Bool) (hη : 0 < η) (hQ : 0 < Q) :
    let δ : ℝ := 1/(Q : ℝ)
    |binCost P α (bottom (j,top)) d η x -
      δ*∑ i ∈ Finset.range Q, leftMajorant P α d η ⟨x,ordinate j Q i top⟩| ≤
      (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 := by
  intro δ
  let F := fun t : ℝ => leftMajorant P α d η ⟨x,t⟩
  let G := fun t : ℝ => F (if top then t else -t)
  let q : ℝ := Q
  have qpos : 0 < q := Nat.cast_pos.mpr hQ
  have dpos : 0 ≤ δ := by dsimp only [δ]; positivity
  have endpoint : (j : ℝ)+q*δ = j+1 := by
    dsimp only [q, δ]
    field_simp [qpos.ne']
  have lip (t u : ℝ) : |G t-G u| ≤ ((P.card : ℝ)/η^2)*|t-u| := by
    cases top
    · simpa only [G, F, Bool.false_eq_true, ite_false, neg_sub_neg, abs_sub_comm u t] using
        leftMajorant_vertical_change P α d hη x (-t) (-u)
    · exact leftMajorant_vertical_change P α d hη x t u
  have integral : (∫ t : ℝ in (j : ℝ)..(j+1), G t) = binCost P α (bottom (j,top)) d η x := by
    cases top
    · change (∫ t : ℝ in (j : ℝ)..(j+1), F (-t)) = ∫ t : ℝ in (-(j : ℝ)-1)..(-(j : ℝ)-1+1), F t
      rw [intervalIntegral.integral_comp_neg, show -(j : ℝ)-1+1 = -(j : ℝ) by ring]
      congr 1
      ring
    · rfl
  have node (i : ℕ) : G ((j : ℝ)+(i : ℝ)*δ) = F (ordinate j Q i top) := by
    simp only [G, ordinate, δ, div_eq_mul_inv, _root_.one_mul]
  have error := real_error G j (j+1) δ ((P.card : ℝ)/η^2) Q dpos endpoint
    (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) lip
  rw [integral] at error
  simp_rw [node] at error
  exact error

end OneSidedPoleQuadrature

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
