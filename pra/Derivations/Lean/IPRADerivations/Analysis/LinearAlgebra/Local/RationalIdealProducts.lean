import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStableLattice
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalStarFixed

/-! # From basis products to multiplication by arbitrary elements

For X in a stable lattice, the j-th column of L(X) is the action
of the j-th basis element on X. The column test produces a single
integral matrix of coordinates, valid for every multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn factorMatrix subst_factorMatrix factor_of_columns
  latticeMem subst_latticeMem latticeMem_congr latticeMem_image)
open RationalCoupled (algMul_comm)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerBasis subst_integerBasis integerRect subst_integerRect
  integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_refl)
open RationalNegacyclic (integer_standard)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg subst_colOfMat
  regRep subst_regRep algMul matMul_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e A d X U j : PTm n}

def idealCoordinates (E A d X : PTm n) := factorMatrix A (regRep E d X) d d

ipra_subst idealCoordinates [subst_factorMatrix,subst_regRep]

theorem ideal_columns (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] columnsIn A (regRep E d X) d d := by
  unfold columnsIn
  ipra_enter [hj] with [comm,base,ia,nz,hd,stable,ix,mem] using [subst_isCommRatAlg,
    subst_integerBasis,subst_integerRect,subst_weight,subst_stableLattice,
    subst_latticeMem,subst_colOfMat,subst_regRep]
  exact latticeMem_congr ia nz hd (integer_product base (integer_standard hj) ix)
    (integer_column (integer_regular base ix) hj)
    (matEq_trans (algMul_comm comm _ _) (matMul_stdCol _ _ _ _ hj))
    (stable_basis base ia nz hd stable ix mem hj)

theorem ideal_factor (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    let R := idealCoordinates E A d X
    Γ ⊢[PRAAx] integerRect R d d ⋏ matEq (matMul A R d d d) (regRep E d X) d d :=
  factor_of_columns ia nz (integer_regular base ix)
    (ideal_columns comm base ia nz hd stable ix mem)

theorem ideal_product (comm : Γ ⊢[PRAAx] isCommRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (hd : Γ ⊢[PRAAx] le one d)
    (stable : Γ ⊢[PRAAx] stableLattice E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mem : Γ ⊢[PRAAx] latticeMem A d X)
    (iu : Γ ⊢[PRAAx] integerRect U d one) :
    Γ ⊢[PRAAx] latticeMem A d (algMul E d X U) := by
  have f := ideal_factor comm base ia nz hd stable ix mem
  exact latticeMem_image ia nz hd f.andE₁ f.andE₂ iu (integer_product base ix iu) (matEq_refl _ _ _)

#print axioms subst_idealCoordinates
#print axioms ideal_columns
#print axioms ideal_factor
#print axioms ideal_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
