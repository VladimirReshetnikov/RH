import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks

/-! # Entry bounds and the maximum absolute numerator

For integral columns the embedded entry bound has a least radius,
given by the height. The upper estimate holds for arbitrary columns. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalColumnBudget (subst_scalar)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open GaussianRationalMetric (subst_bounded)
open RationalEmbeddedLength (entries entries_at subst_entries)
open RationalGaussianEmbedding (subst_embed bounded_embed_iff)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i H : PTm n}

theorem entries_of_le (h : Γ ⊢[PRAAx] le (height X d) H) :
    Γ ⊢[PRAAx] entries X d one H := by
  unfold entries RationalEmbeddedLength.column
  ipra_enter [hj,hi] with [h] using [subst_bounded,subst_embed,subst_cell,subst_height]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_bounded,subst_embed,subst_cell]
  exact bounded_radius_mono_one (le_trans (cell_le _ hi) h) (RationalColumnBudget.bound _)

theorem entries_height (X d : PTm n) : Γ ⊢[PRAAx] entries X d one (height X d) :=
  entries_of_le (le_refl _)

theorem le_of_entries (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] entries X d one H) :
    Γ ⊢[PRAAx] le (height X d) H := by
  apply height_le
  ipra_enter [hi] with [ix,h] using [subst_integerRect,subst_entries,subst_scalar,subst_cell]
  have e := (bounded_embed_iff _ _ (le_refl one)).iffMp (entries_at h hi (le_refl one))
  exact le_congr (Common.mul_one_right _) (Common.mul_one_right _)
    (le_congr (.eqRefl _) (congrMul (.eqRefl _) (integer_at ix hi (le_refl one))) e)

theorem entries_iff (ix : Γ ⊢[PRAAx] integerRect X d one) (H : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (entries X d one H) (le (height X d) H) :=
  Prf.iffI (.impI (le_of_entries ix.wk Prf.hyp0)) (.impI (entries_of_le Prf.hyp0))

#print axioms entries_of_le
#print axioms entries_height
#print axioms le_of_entries
#print axioms entries_iff

end LeanProofs.IPRA.Analysis.RationalColumnHeight
