import IPRADerivations.Analysis.Complex.TaylorRectangle
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

/-! # Sampling a closed Taylor rectangle on an aligned rational grid

Any positive denominator that places the left edge on a grid column
gives a vertex in the same rectangle within two grid units.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid

open ComplexQuarticBoxCover (InBox left half_le_left)

noncomputable def vertex (S H i j : ℕ) : ℂ := ⟨(i : ℝ)/S,(j : ℝ)/S-H⟩

/-- Scaling the box by a multiple of `16 * L` puts its left edge on an integer column. -/
theorem scaled_left (B L : ℕ) (hL : 0 < L) :
    ((B*(16*L) : ℕ) : ℝ)*left L = ((B*(8*L+1) : ℕ) : ℝ) := by
  unfold left
  push_cast
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- The grid vertices between the first active column and the right edge lie in the box. -/
theorem vertex_in_box_of_scale {L H S N : ℕ} (hs : 0 < S) (ha : (S : ℝ)*left L = (N : ℝ))
    {i j : ℕ} (hfirst : N ≤ i) (hi : i ≤ 4*S) (hj : j ≤ 2*H*S) :
    InBox L H (vertex S H i j) := by
  have hS : 0 < (S : ℝ) := Nat.cast_pos.2 hs
  have hi' : (i : ℝ) ≤ 4*(S : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2*(H : ℝ)*(S : ℝ) := by exact_mod_cast hj
  refine ⟨?_,?_,abs_le.2 ⟨?_,?_⟩⟩
  · change left L ≤ (i : ℝ)/S
    apply (le_div_iff₀ hS).2
    rw [_root_.mul_comm, ha]
    exact_mod_cast hfirst
  · change (i : ℝ)/S ≤ 4
    exact (div_le_iff₀ hS).2 hi'
  · change -(H : ℝ) ≤ (j : ℝ)/S-H
    linarith only [show 0 ≤ (j : ℝ)/S by positivity]
  · change (j : ℝ)/S-(H : ℝ) ≤ H
    have h := (div_le_iff₀ hS).2 hj'
    linarith only [h]

private theorem gridFloor (S : ℕ) (hs : 0 < (S : ℝ)) (x : ℝ) (hx : 0 ≤ x) :
    |x-(⌊(S : ℝ)*x⌋₊ : ℝ)/S| ≤ 1/S := by
  have hlo : (⌊(S : ℝ)*x⌋₊ : ℝ)/S ≤ x :=
    (div_le_iff₀ hs).2 (by rw [_root_.mul_comm x]; exact Nat.floor_le (mul_nonneg hs.le hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), sub_le_iff_le_add', ← add_div, le_div_iff₀ hs,
    _root_.mul_comm x]
  exact (Nat.lt_floor_add_one ((S : ℝ)*x)).le

/-- Round both coordinates down, after shifting the height to start at zero. -/
theorem exists_near_vertex_of_scale {L H S N : ℕ} (hS : 0 < S)
    (hLeft : (S : ℝ)*left L = (N : ℝ)) {z : ℂ} (hz : InBox L H z) :
    ∃ i : Fin (4*S+1), ∃ j : Fin (2*H*S+1), N ≤ i.val ∧
      InBox L H (vertex S H i.val j.val) ∧ ‖z-vertex S H i.val j.val‖ ≤ 2/(S : ℝ) := by
  have hs : 0 < (S : ℝ) := Nat.cast_pos.2 hS
  have hx : 0 ≤ z.re := by linarith [(half_le_left L).trans hz.1]
  have hy := abs_le.1 hz.2.2
  have hy₀ : 0 ≤ z.im+(H : ℝ) := by linarith [hy.1]
  have hF : (N : ℝ) ≤ (S : ℝ)*z.re := by
    rw [← hLeft]
    exact mul_le_mul_of_nonneg_left hz.1 hs.le
  have hi₀ : N ≤ ⌊(S : ℝ)*z.re⌋₊ := Nat.le_floor hF
  have hi₁ : ⌊(S : ℝ)*z.re⌋₊ ≤ 4*S := Nat.floor_le_of_le (by
    push_cast
    rw [_root_.mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hz.2.1 hs.le)
  have hj₁ : ⌊(S : ℝ)*(z.im+(H : ℝ))⌋₊ ≤ 2*H*S := Nat.floor_le_of_le (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hs.le])
  let i : Fin (4*S+1) := ⟨_,Nat.lt_succ_of_le hi₁⟩
  let j : Fin (2*H*S+1) := ⟨_,Nat.lt_succ_of_le hj₁⟩
  refine ⟨i,j,hi₀,vertex_in_box_of_scale hS hLeft hi₀ hi₁ hj₁,
    (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |z.re-(i.val : ℝ)/S| + |z.im-((j.val : ℝ)/S-H)| ≤ 2/(S : ℝ)
  rw [show z.im-((j.val : ℝ)/S-H) = z.im+H-(j.val : ℝ)/S by ring,
    show 2/(S : ℝ) = 1/S+1/S by ring]
  exact add_le_add (gridFloor S hs z.re hx) (gridFloor S hs (z.im+H) hy₀)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid
