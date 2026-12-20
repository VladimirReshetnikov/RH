import IPRADerivations.Analysis.Complex.TaylorRectangle
import IPRADerivations.AnalyticNumberTheory.Zeta.PrincipalApproximantBounds

/-!
# Finite principal grid for the exact right-hand box

The rectangular mesh contains the exact rational left edge. At each
tested vertex the concrete corrected partial sum pays the difference
from the actual principal regularization. Its Cauchy derivative cap
pays the remaining distance from a vertex to a point of the box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid

open Complex Metric Set DirichletCharacter
open ComplexQuarticBoxCover (InBox left half_le_left box_norm)
open PrincipalApproximantBounds (principalPartial principalPartial_error_le derivativeCap
  norm_principal_derivative_le)

def truncationBase (q H D : ℕ) : ℕ := 8*q*(H+4)*(H+5)*D
def truncation (q H D : ℕ) : ℕ := (truncationBase q H D)^2

def meshBase (q H D : ℕ) : ℕ := 8*D*derivativeCap q H
def denominator (q L H D : ℕ) : ℕ := meshBase q H D*(16*L)
def first (q L H D : ℕ) : ℕ := meshBase q H D*(8*L+1)

noncomputable def vertex (S H i j : ℕ) : ℂ := ⟨(i : ℝ)/S,(j : ℝ)/S-H⟩

theorem mesh_pos (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D) :
    0 < denominator q L H D := by unfold denominator meshBase derivativeCap; positivity

/-- The first active column lies exactly on the left edge. -/
theorem denominator_mul_left (q L H D : ℕ) (hL : 0 < L) :
    (denominator q L H D : ℝ)*left L = (first q L H D : ℝ) := by
  unfold denominator first left
  push_cast
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- All active rational vertices are inside that same closed report box. -/
theorem vertex_in_box (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D)
    {i j : ℕ} (hfirst : first q L H D ≤ i) (hi : i ≤ 4*denominator q L H D)
    (hj : j ≤ 2*H*denominator q L H D) : InBox L H (vertex (denominator q L H D) H i j) := by
  let S := denominator q L H D
  have hS : 0 < (S : ℝ) := Nat.cast_pos.2 (mesh_pos q L H D hq hL hD)
  have hi' : (i : ℝ) ≤ 4*(S : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2*(H : ℝ)*(S : ℝ) := by exact_mod_cast hj
  refine ⟨?_,?_,abs_le.2 ⟨?_,?_⟩⟩
  · change left L ≤ (i : ℝ)/S
    apply (le_div_iff₀ hS).2
    rw [_root_.mul_comm, denominator_mul_left q L H D hL]
    exact_mod_cast hfirst
  · change (i : ℝ)/S ≤ 4
    exact (div_le_iff₀ hS).2 hi'
  · change -(H : ℝ) ≤ (j : ℝ)/S-H
    linarith only [show 0 ≤ (j : ℝ)/S by positivity]
  · change (j : ℝ)/S-(H : ℝ) ≤ H
    have h := (div_le_iff₀ hS).2 hj'
    linarith only [h]

/-- The finite vertex checks on the explicit principal approximant. -/
def GridCertified (q L H D : ℕ) : Prop :=
  let S := denominator q L H D
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
    1/(D : ℝ) ≤ ‖principalPartial q (truncation q H D) (vertex S H i.val j.val)‖

private theorem gridFloor (S : ℕ) (hs : 0 < (S : ℝ)) (x : ℝ) (hx : 0 ≤ x) :
    |x-(⌊(S : ℝ)*x⌋₊ : ℝ)/S| ≤ 1/S := by
  have hlo : (⌊(S : ℝ)*x⌋₊ : ℝ)/S ≤ x :=
    (div_le_iff₀ hs).2 (by rw [_root_.mul_comm x]; exact Nat.floor_le (mul_nonneg hs.le hx))
  rw [abs_of_nonneg (sub_nonneg.mpr hlo), sub_le_iff_le_add', ← add_div, le_div_iff₀ hs,
    _root_.mul_comm x]
  exact (Nat.lt_floor_add_one ((S : ℝ)*x)).le

/-- Rounding down chooses a tested vertex within two grid units. -/
theorem exists_near_vertex (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    {z : ℂ} (hz : InBox L H z) :
    let S := denominator q L H D
    ∃ i : Fin (4*S+1), ∃ j : Fin (2*H*S+1), first q L H D ≤ i.val ∧
      InBox L H (vertex S H i.val j.val) ∧ ‖z-vertex S H i.val j.val‖ ≤ 2/(S : ℝ) := by
  let S := denominator q L H D
  have hs : 0 < (S : ℝ) := Nat.cast_pos.2 (mesh_pos q L H D (NeZero.pos q) hL hD)
  have hLeft : (S : ℝ)*left L = (first q L H D : ℝ) := denominator_mul_left q L H D hL
  have hx : 0 ≤ z.re := by linarith [(half_le_left L).trans hz.1]
  have hy := abs_le.1 hz.2.2
  have hy₀ : 0 ≤ z.im+(H : ℝ) := by linarith [hy.1]
  have hF : (first q L H D : ℝ) ≤ (S : ℝ)*z.re := by
    rw [← hLeft]
    exact mul_le_mul_of_nonneg_left hz.1 hs.le
  have hi₀ : first q L H D ≤ ⌊(S : ℝ)*z.re⌋₊ := Nat.le_floor hF
  have hi₁ : ⌊(S : ℝ)*z.re⌋₊ ≤ 4*S := Nat.floor_le_of_le (by
    push_cast
    rw [_root_.mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hz.2.1 hs.le)
  have hj₁ : ⌊(S : ℝ)*(z.im+(H : ℝ))⌋₊ ≤ 2*H*S := Nat.floor_le_of_le (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hs.le])
  let i : Fin (4*S+1) := ⟨_,Nat.lt_succ_of_le hi₁⟩
  let j : Fin (2*H*S+1) := ⟨_,Nat.lt_succ_of_le hj₁⟩
  refine ⟨i,j,hi₀,vertex_in_box q L H D (NeZero.pos q) hL hD hi₀ hi₁ hj₁,
    (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  change |z.re-(i.val : ℝ)/S| + |z.im-((j.val : ℝ)/S-H)| ≤ 2/(S : ℝ)
  rw [show z.im-((j.val : ℝ)/S-H) = z.im+H-(j.val : ℝ)/S by ring,
    show 2/(S : ℝ) = 1/S+1/S by ring]
  exact add_le_add (gridFloor S hs z.re hx) (gridFloor S hs (z.im+H) hy₀)

/-- One explicit truncation length pays a quarter of the requested
margin uniformly on the right box. -/
theorem principal_partial_box_error (q L H D : ℕ) [NeZero q] (hD : 0 < D)
    {z : ℂ} (hz : InBox L H z) :
    ‖principalPartial q (truncation q H D) z-LFunctionTrivChar₁ q z‖ ≤ 1/(4*(D : ℝ)) := by
  let B : ℝ := (H : ℝ)+4
  let N := truncation q H D
  let A : ℝ := truncationBase q H D
  have hq : 0 < q := NeZero.pos q
  have hA : 0 < A := by unfold A truncationBase; positivity
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hN : 0 < N := by unfold N truncation truncationBase; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hσ : (1/2 : ℝ) ≤ z.re := (half_le_left L).trans hz.1
  have hz₀ : 0 < z.re := (by norm_num : (0 : ℝ) < 1/2).trans_le hσ
  have hB := box_norm hz
  have hsub : ‖z-1‖ ≤ B+1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hB])
  have hroot : ((N : ℕ) : ℝ)^(-(1/2) : ℝ) = A⁻¹ := by
    rw [Real.rpow_neg hN₀.le, ← Real.sqrt_eq_rpow]
    have h : (N : ℝ) = A^2 := by unfold N A truncation; push_cast; rfl
    rw [h,Real.sqrt_sq hA.le]
  have hp : (N : ℝ)^(-z.re)/z.re ≤ A⁻¹/(1/2) := by
    refine (div_le_div_of_nonneg_right ?_ hz₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ)
    rw [← hroot]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have hcoeff : ‖z-1‖*‖z‖ ≤ (B+1)*B := mul_le_mul hsub hB (norm_nonneg _) (by positivity)
  refine (principalPartial_error_le q N hN hz₀).trans ?_
  calc
    _ ≤ (q : ℝ)*((B+1)*B*(A⁻¹/(1/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hp (by positivity) (by positivity)) hq'.le
    _ = _ := by
      have hAeq : A = 8*(q : ℝ)*B*(B+1)*(D : ℝ) := by
        unfold A truncationBase B
        push_cast
        ring
      rw [hAeq]
      field_simp [hq'.ne', hD'.ne', show B ≠ 0 by positivity, show B+1 ≠ 0 by positivity]
      ring

/-- The Cauchy cap provides a modulus of continuity on the convex box. -/
theorem principal_box_change (q L H : ℕ) [NeZero q] {z w : ℂ}
    (hz : InBox L H z) (hw : InBox L H w) :
    ‖LFunctionTrivChar₁ q z-LFunctionTrivChar₁ q w‖ ≤ (derivativeCap q H : ℝ)*‖z-w‖ :=
  norm_box_change_of_deriv_le (differentiable_LFunctionTrivChar₁ q)
    (fun x => norm_principal_derivative_le q H (z := x)) hz hw

theorem mesh_payment_of_cap_le (q L H D C : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D)
    (hC : (C : ℝ) ≤ (derivativeCap q H : ℝ)) :
    (C : ℝ)*(2/(denominator q L H D : ℝ)) ≤ 1/(4*(D : ℝ)) := by
  let S := denominator q L H D
  have hS : (0 : ℝ) < S := Nat.cast_pos.2 (mesh_pos q L H D hq hL hD)
  refine (mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ 2/S)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hS (by positivity), _root_.one_mul]
  calc
    _ = 8*(D : ℝ)*(derivativeCap q H : ℝ) := by ring
    _ ≤ S := by
      exact_mod_cast (show 8*D*derivativeCap q H ≤ S from
        Nat.le_mul_of_pos_right _ (by positivity : 0 < 16*L))

/-- Any function whose box variation over two mesh steps and whose vertex
approximation error each stay within `1/(4D)` inherits a uniform `1/(2D)`
lower bound from checked `1/D` vertex margins. -/
theorem box_margin_of_vertices (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (F V : ℂ → ℂ)
    (heval : ∀ w, InBox L H w → ‖V w-F w‖ ≤ 1/(4*(D : ℝ)))
    (hchange : ∀ z w, InBox L H z → InBox L H w → ‖z-w‖ ≤ 2/(denominator q L H D : ℝ) →
      ‖F z-F w‖ ≤ 1/(4*(D : ℝ)))
    (hc : let S := denominator q L H D
      ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
        1/(D : ℝ) ≤ ‖V (vertex S H i.val j.val)‖) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖F z‖ := by
  let S := denominator q L H D
  obtain ⟨i,j,hi,hw,hdist⟩ := exists_near_vertex q L H D hL hD hz
  let w := vertex S H i.val j.val
  have hcert : 1/(D : ℝ) ≤ ‖V w‖ := hc i j hi
  have he := heval w hw
  have ht := hchange z w hz hw hdist
  have hp := norm_sub_norm_le (V w) (F w)
  have hf := norm_sub_norm_le (F w) (F z)
  rw [norm_sub_rev] at hf
  have hadd : (1 : ℝ)/D = 1/(4*(D : ℝ))+1/(4*(D : ℝ))+1/(2*(D : ℝ)) := by ring
  rw [hadd] at hcert
  linarith only [hcert,he,hp,hf,ht]

/-- Each checked finite vertex margin transfers to the actual
regularized principal function everywhere on the box. -/
theorem principal_box_margin_of_vertices (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (V : ℂ → ℂ) (heval : ∀ w, InBox L H w →
      ‖V w-LFunctionTrivChar₁ q w‖ ≤ 1/(4*(D : ℝ)))
    (hc : let S := denominator q L H D
      ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
        1/(D : ℝ) ≤ ‖V (vertex S H i.val j.val)‖) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖ :=
  box_margin_of_vertices q L H D hL hD (LFunctionTrivChar₁ q) V heval
    (fun _ _ hz hw hdist =>
      (principal_box_change q L H hz hw).trans
        ((mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg _)).trans
          (mesh_payment_of_cap_le q L H D (derivativeCap q H)
            (NeZero.pos q) hL hD le_rfl)))
    hc hz

/-- Each checked finite vertex margin transfers to the actual
regularized principal function everywhere on the box. -/
theorem principal_box_margin (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hc : GridCertified q L H D) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖ :=
  principal_box_margin_of_vertices q L H D hL hD (principalPartial q (truncation q H D))
    (fun _ hw => principal_partial_box_error q L H D hD hw) hc hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid
