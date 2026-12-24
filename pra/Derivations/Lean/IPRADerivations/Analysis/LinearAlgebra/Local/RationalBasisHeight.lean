import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisBox
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightBounds

/-! # Multiplication and norm bounds in coefficient height

If every structure constant has magnitude at most D, the same
factor d² D controls multiplication and the d-th root of the
absolute norm. Both bounds allow zero columns. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height subst_height)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalStarAlgebraTraceForm (algMul isCommRatAlg)
open RationalColumnHeight (entries_height le_of_entries)
open RationalEmbeddedLength (entries_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y Z V C : PTm n}

def factor (d D : PTm n) := d*d*D

ipra_subst factor

theorem height_product (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one) :
    Γ ⊢[PRAAx] le (height (algMul E d X Y) d) (factor d D * height Y d * height X d) := by
  have h := le_of_entries (integer_product base ix iy)
    (entries_mul (regular_entries alg cap (entries_height X d)) (entries_height Y d))
  exact le_congr (.eqRefl _) (by unfold factor; ipra_ring) h

theorem norm_le_height (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] le (norm E d X) (pw (factor d D) d * pw (height X d) d) :=
  bound_of_box (box_of_entries _ alg base cap (le_refl _)) ix (entries_height X d)

#print axioms height_product
#print axioms norm_le_height

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
