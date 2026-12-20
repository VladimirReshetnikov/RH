import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # Signed unit bins and smoothing weights for vertical contours -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContour

/-- A smoothing weight for a vertical line, indexed by absolute height. -/
noncomputable def weight (H j : ℕ) : ℝ :=
  if j = 0 then 8 else if j < H then 2/(j : ℝ) else 4*(H : ℝ)/(j : ℝ)^2

/-- The unit bins indexed by absolute height and choice of side of the real axis. -/
def bins (J : ℕ) : Finset (ℕ × Bool) := (Finset.range (J+1)).product Finset.univ

open scoped BigOperators

/-- Split each signed sum into its upper and lower unit bins. -/
theorem sum_signed_bins {A : Type*} [AddCommMonoid A] (J : ℕ) (f : ℕ × Bool → A) :
    (∑ b ∈ bins J, f b) = ∑ j ∈ Finset.range (J+1), (f (j,true)+f (j,false)) := by
  exact (Finset.sum_product (Finset.range (J+1)) Finset.univ f).trans
    (Finset.sum_congr rfl fun j _ => Fintype.sum_bool (fun top => f (j,top)))

noncomputable def bottom (b : ℕ × Bool) : ℝ :=
  if b.2 then b.1 else -(b.1 : ℝ)-1

theorem bin_height (b : ℕ × Bool) : |bottom b+1/2| ≤ (b.1 : ℝ)+1/2 := by
  have h : (0 : ℝ) ≤ (b.1 : ℝ) := Nat.cast_nonneg _
  unfold bottom
  split <;> exact abs_le.2 ⟨by linarith, by linarith⟩

theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split_ifs <;> positivity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorContour
