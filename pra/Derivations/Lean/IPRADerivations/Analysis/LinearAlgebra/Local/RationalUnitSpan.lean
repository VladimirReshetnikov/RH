import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity

/-! # A member of relative size one generates the whole ideal

The principal sublattice has the same determinant as the ambient
ideal. Equality of lattices makes every other member a multiple and
identifies the class of the ideal with the class of the order. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralAdjugate (adj weight)
open RationalIntegralBlocks (integerRect integer_regular)
open RationalCosetCode (latticeMem sameLattice sameLattice_of_index sameLattice_symm
  sameLattice_left sameLattice_right sameLattice_mem)
open RationalMatrixAlgebra (identityMat matMul_id_right matEq_symm)
open RationalMatrixScaling (scaleMat_one)
open RationalStarAlgebraTraceForm (regRep)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X Y : PTm n}

theorem unit_span (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) (size : Γ ⊢[PRAAx] relativeSize E A d X ≐ one) :
    let U := idealCoordinates E A d X
    Γ ⊢[PRAAx] sameLattice A (regRep E d X) d U (adj U d) := by
  have base := ord.andE₂.andE₁
  have cols := ideal_columns ord.andE₁.andE₁ base a.andE₁ a.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ a.andE₂.andE₂ ix mx
  have eq : Γ ⊢[PRAAx] weight A d ≐ norm E d X :=
    ipra_chain [← Common.mul_one_right (weight A d),congrMul (.eqRefl _) size.eqSymm,
      ideal_relative_exact ord a ix mx]
  exact sameLattice_of_index a.andE₁ a.andE₂.andE₁ (integer_regular base ix) cols eq

theorem unit_divides (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) (size : Γ ⊢[PRAAx] relativeSize E A d X ≐ one)
    (lx : Γ ⊢[PRAAx] neg (vecZero X d)) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (my : Γ ⊢[PRAAx] latticeMem A d Y) :
    Γ ⊢[PRAAx] principalMem E d X Y :=
  sameLattice_mem (integer_regular ord.andE₂.andE₁ ix) (norm_nonzero ord.andE₁ lx)
    a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iy
    (sameLattice_symm (unit_span ord a ix mx size)) my

theorem unit_homothety (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) (size : Γ ⊢[PRAAx] relativeSize E A d X ≐ one)
    (lx : Γ ⊢[PRAAx] neg (vecZero X d)) :
    Γ ⊢[PRAAx] homothetyBit E e d D A (identityMat d) ≐ one := by
  have span := sameLattice_symm (unit_span ord a ix mx size)
  have left := sameLattice_left span (matEq_symm (matMul_id_right (regRep E d X) d d))
  exact equivalent_of_span ord a (order_ideal ord) (le_refl one) lx
    (sameLattice_right left (matEq_symm (scaleMat_one A d d)))

#print axioms unit_span
#print axioms unit_divides
#print axioms unit_homothety

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
