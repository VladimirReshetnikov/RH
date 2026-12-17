import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoupledKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedSubframe

/-! # The coupled term vanishes on a shared final block

Clear the omitted coordinates independently on each side. The two
remaining coordinate families give a kernel of the coupled matrix
because its off-diagonal blocks read only the last coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis

open_ipra
open PairedDiscriminants (magnitude subst_magnitude)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (matNeg zeroMat matMul_hcat_vcat matMul_vcat_left matAdd_zero_left
  matEq_vcatMat matAdd_congr_matEq matMul_zero_left)
open RationalBorderScale (border)
open RationalBorderedColumns (subframe adjusted restrict_last)
open RationalCoupled (corner coupled coupled_zero)
open RationalMatrixAlgebra
open RationalMetricGraph (Coordinates)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B X V p h d j k A C Y A' C' t M P : PTm n}

theorem RationalCoupled.corner_columns (D X V j h : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (corner D j h) (vcatMat X V j h h) (j+h) (j+h) h)
      (vcatMat (zeroMat j h) (matMul D V h h h) j h h) (j+h) h := by
  refine matEq_trans (matMul_hcat_vcat _ _ _ _ (j+h) j h h)
    (matEq_trans (matAdd_congr_matEq (matMul_zero_left _ _ _ _) (matEq_refl _ _ _))
      (matEq_trans (matAdd_zero_left _ _ _) ?_))
  exact matEq_trans (matMul_vcat_left _ _ V j h h h)
    (matEq_vcatMat (matMul_zero_left _ _ _ _) (matEq_refl _ _ _))

namespace PairedDiscriminants.TracePair

theorem term_of_kernel (N : PTm n)
    (ker : let D := corner (matNeg (border N h) h h) (t*h) h
           let b := t*h+h
           Γ ⊢[PRAAx] magnitude (determinant (coupled M D D P b) (b+b)) ≐ zero) :
    Γ ⊢[PRAAx] frameTerm M P N t h ≐ zero := by
  let D := corner (matNeg (border N h) h h) (t*h) h
  have dim : Γ ⊢[PRAAx] (t+one)*h ≐ t*h+h := by ipra_ring
  unfold frameTerm
  refine Prf.eqTrans (congrAp1 isqrtF ?_) isqrt_zero
  refine Prf.eqTrans ?_ ker
  ipra_congr (magnitude (determinant (coupled (var 0) (var 1) (var 1) (var 2) (var 3))
    (var 3 + var 3)) : PTm 4) with [.eqRefl M,.eqRefl D,.eqRefl P,dim]
    using [subst_magnitude,RationalScalarDeterminantGaussianEmbedding.subst_determinant,
      RationalCoupled.subst_coupled,PTm.subst_add]

theorem shared_term (x y : Coordinates n) (N : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (frame : Γ ⊢[PRAAx] x.frame F p h (t*h+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (vcatMat A (identityMat k) (t*h) k k) (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k) d k)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) (t*h+k) h h) d (t*h+k+h) h)
      (matMul F (vcatMat X V (t*h+k) h h) d (t*h+k+h) h) d h)
    (back : Γ ⊢[PRAAx] y.frame B p h (t*h+k) d)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (vcatMat A' (identityMat k) (t*h) k k) (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (t*h+k) h k) d (t*h+k+h) k) d k)
    (left : Γ ⊢[PRAAx] matEq M (subframe (x.products B N h (t*h+k) d) (t*h) k h) (t*h+h) (t*h+h))
    (right : Γ ⊢[PRAAx] matEq P (subframe (y.products F N h (t*h+k) d) (t*h) k h) (t*h+h) (t*h+h)) :
    Γ ⊢[PRAAx] frameTerm M P N t h ≐ zero := by
  let r := t*h
  let U := adjusted A Y r k h
  let W := adjusted A' X r k h
  let D := matNeg (border N h) h h
  have a := restrict_last (x.shared_reduction N frame tail last)
  have b := restrict_last (y.shared_reduction N back rev (matEq_symm last))
  have l := matEq_trans (matMul_congr_left _ _ _ _ left) a
  have q := matEq_trans (matMul_congr_left _ _ _ _ right) b
  apply term_of_kernel
  exact coupled_zero hh (bot U (identityMat h) r h h)
    (matEq_trans l (matEq_symm (RationalCoupled.corner_columns D W V r h)))
    (matEq_trans (RationalCoupled.corner_columns D U (identityMat h) r h) (matEq_symm q))

#print axioms term_of_kernel
#print axioms shared_term

end PairedDiscriminants.TracePair
end LeanProofs.IPRA.Analysis
