import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPositiveDefiniteEquivalence
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNonzero
import IPRADerivations.Core.OrderTactics

/-! # Column height respects integral equality and detects zero

The zero criterion works with arbitrary denominators. Equality of
heights for equivalent columns uses denominator one on both sides. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalColumnHeight

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalColumnBudget (subst_scalar)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalArgmin (subst_rationalEq)
open RationalEmbeddedLength (entries_congr)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra (matEq matEq_symm)
open RationalNonzero (zero_iff_zabs)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y d i H : PTm n}

theorem height_congr (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (eq : Γ ⊢[PRAAx] matEq X Y d one) :
    Γ ⊢[PRAAx] height X d ≐ height Y d :=
  le_antisymm (le_of_entries ix (entries_congr eq (entries_height _ _)))
    (le_of_entries iy (entries_congr (matEq_symm eq) (entries_height _ _)))

theorem height_zero (h : Γ ⊢[PRAAx] vecZero X d) :
    Γ ⊢[PRAAx] height X d ≐ zero := by
  refine le_antisymm (height_le ?_) (zero_le _)
  ipra_enter [hi] with [h] using [subst_vecZero,subst_scalar,subst_cell]
  have eq := (zero_iff_zabs _).iffMp (vecZero_at h hi)
  exact le_congr eq.eqSymm (.eqRefl _) (le_refl _)

theorem zero_of_height_zero (h : Γ ⊢[PRAAx] height X d ≐ zero) :
    Γ ⊢[PRAAx] vecZero X d := by
  unfold vecZero
  ipra_enter [hi] with [h] using [subst_height,subst_rationalEq,subst_cell,subst_scalarZero]
  exact (zero_iff_zabs _).iffMpr
    (le_antisymm (le_congr (.eqRefl _) h (cell_le _ hi)) (zero_le _))

theorem height_pos (h : Γ ⊢[PRAAx] neg (vecZero X d)) :
    Γ ⊢[PRAAx] le one (height X d) :=
  OrderTactics.one_le_of_ne_zero (.impI (.impE h.wk (zero_of_height_zero Prf.hyp0)))

#print axioms height_congr
#print axioms height_zero
#print axioms zero_of_height_zero
#print axioms height_pos

end LeanProofs.IPRA.Analysis.RationalColumnHeight
