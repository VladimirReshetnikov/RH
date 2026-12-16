import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockEqualizer
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockStack
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProjectedSide

/-! # Common width from the field-linear tests

The rational test rows need only have the same kernel as a field
matrix. Allow changes of row coordinates in both directions, then
compute the common width from the stacked field equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat isBlockAlgMat_sub subst_isBlockAlgMat)
open RationalBlockMatrices (vcatMat subst_vcatMat)
open RationalBlockRank (count projection_zero kernel_width_at stack_zero unstack_zero stack_field)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_right)
open RationalExceptionalImage (certificate)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a P H U V G b e m τ M f R B D L k : PTm n}

private theorem factor_zero {X p : PTm n}
    (eq : Γ ⊢[PRAAx] matEq G (matMul D B e e b) e b)
    (kill : Γ ⊢[PRAAx] matEq (matMul B X e b p) (zeroMat e p) e p) :
    Γ ⊢[PRAAx] matEq (matMul G X e b p) (zeroMat e p) e p :=
  matEq_trans (matMul_congr_left X e b p eq)
    (matEq_trans (matMul_assoc D B X e e b p)
      (matEq_trans (matMul_congr_right D e e p kill) (matMul_zero_right _ _ _ _)))

def jointRank (U V B b e k f : PTm n) :=
  count (vcatMat (matSub U V b b) B b e b) (k+two) k (two*f)

theorem field_width (x : Cut n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (data : Γ ⊢[PRAAx] x.prepared P H U V G b e m τ M f)
    (cert : Γ ⊢[PRAAx] certificate (matMul G x.extra e b x.q) R e x.q)
    (field : Γ ⊢[PRAAx] isRatField E a (two*f))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a k k (two*f) V)
    (hb : Γ ⊢[PRAAx] isBlockAlgMat E a two k (two*f) B)
    (cols : Γ ⊢[PRAAx] b ≐ k*(two*f)) (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (read : Γ ⊢[PRAAx] matEq G (matMul D B e e b) e b)
    (back : Γ ⊢[PRAAx] matEq B (matMul L G e e b) e b) :
    Γ ⊢[PRAAx] x.p ≐ two*f*monus k (jointRank U V B b e k f) := by
  have size : Γ ⊢[PRAAx] b+e ≐ (k+two)*(two*f) :=
    (congrAdd cols rows).eqTrans (by ipra_ring)
  have stack := stack_field (isBlockAlgMat_sub hu hv) hb
  ipra_rw [← cols,← rows] at stack using [subst_isBlockAlgMat,subst_vcatMat,subst_matSub]
  have z := projection_zero field stack
  ipra_rw [← size,← cols] at z using [subst_matEq,subst_matMul,subst_zeroMat]
  have parts := unstack_zero z
  have span := x.span sp pp data cert parts.andE₁ (factor_zero read parts.andE₂)
  have inv := x.first_inverse data.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have xy := x.kernel data
  have kill := stack_zero xy.andE₁ (factor_zero back xy.andE₂)
  exact kernel_width_at field stack size cols inv kill span

#print axioms field_width

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
