import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisHeight
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeSize
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRepresentationTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShortMember

/-! # Bounding the index of a short principal sublattice

If the short member generates a sublattice, the ambient index
cancels out of the norm estimate. The remaining bound depends
only on the dimension and the structure constants. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalShortMultiple (shortMember short_member)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnHeight (height)
open RationalStarAlgebraTraceForm (isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A R X : PTm n}

def shortBound (d D : PTm n) := pw (factor d D) d

ipra_subst shortBound [subst_factor]

theorem short_norm (alg : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (h : Γ ⊢[PRAAx] le (pw (height X d) d) (weight A d)) :
    Γ ⊢[PRAAx] le (norm E d X) (weight A d * shortBound d D) :=
  le_trans (norm_le_height alg base cap ix)
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left (shortBound d D) h))

theorem short_index (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (cap : Γ ⊢[PRAAx] boundedEntries E d d D)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (eq : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d (shortMember A d)) d d) :
    Γ ⊢[PRAAx] le one (weight R d) ⋏ le (weight R d) (shortBound d D) := by
  ipra_rcases short_member ia nz hd as ⟨ix,live,_,small⟩
  have size := relative_size base ia nz ix ir eq
  have pos := relative_positive base ia nz ix ir eq (norm_nonzero field live)
  have upper := (relative_cutoff (shortBound d D) base ia nz ix ir eq).iffMpr
    (short_norm field.andE₁ base cap ix small)
  exact .andI (le_congr (.eqRefl _) size pos) (le_congr size (.eqRefl _) upper)

#print axioms subst_shortBound
#print axioms short_norm
#print axioms short_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
