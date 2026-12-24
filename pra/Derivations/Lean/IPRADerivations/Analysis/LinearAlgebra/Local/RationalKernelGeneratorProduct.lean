import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelProductResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrecisionCongruence

/-! # Multiplying two generator products at a common precision

The moduli multiply, while the normalized product remains one modulo k.
The new error column is W + R W′. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalAlgebraQuotient (view scalar)
open RationalBlockTriangular (matAdd)
open RationalIntegralBlocks (integer_add)
open RationalMatrixAlgebra (matEq_trans)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m m' k X Y R W X' Y' R' W' : PTm n}

theorem product_residue_mul (ord : Γ ⊢[PRAAx] orderData E e d D)
    (h : Γ ⊢[PRAAx] productResidue E e d m k X Y R W)
    (h' : Γ ⊢[PRAAx] productResidue E e d m' k X' Y' R' W') :
    Γ ⊢[PRAAx] productResidue E e d (m*m') k (algMul E d X X') (algMul E d Y Y')
      (algMul E d R R') (matAdd W (algMul E d R W') d one) := by
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  unfold productResidue at h h' ⊢
  ipra_rcases h as ⟨ix,iy,ir,iw,xy,err⟩
  ipra_rcases h' as ⟨ix',iy',ir',iw',xy',err'⟩
  refine ipra_and [integer_product base ix ix',integer_product base iy iy',
    integer_product base ir ir',integer_add iw (integer_product base ir iw'),?_,?_]
  · refine matEq_trans ?_ (nat_scale_mul m m' (algMul E d R R') d one)
    ipra_alg_expr c with [xy,xy']
    linear_combination view c X' * view c Y' * xy + scalar c (natCode m) * view c R * xy'
  · ipra_alg_expr c with [err,err']
    linear_combination err + view c R * err'

#print axioms product_residue_mul

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
