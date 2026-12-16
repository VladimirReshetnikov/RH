import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftBasis
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLiftGram

/-! # The integral lift and its exact discriminant

The section measures the index on the constraint side. Keep its
determinant separate from the determinant on the kernel so that
arithmetic estimates can later be applied to just the section. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalGramFactors (disc)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (sectionOf)
open RationalIntegralSplitting (head)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B R L H b a d : PTm n}

def sectionDet (R a d : PTm n) :=
  determinant (matMul R (sectionOf R a d) a d a) a

def liftImage (A R a b d : PTm n) := matMul A (head R a d) b d b

theorem lift_volume (dim : Γ ⊢[PRAAx] d ≐ a+b)
    (bal : Γ ⊢[PRAAx] balance H H A B R L b d a)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (vcatMat R B a b d) d))
    (nh : Γ ⊢[PRAAx] nonzero (determinant H b)) :
    let V := head R a d
    let F := liftImage A R a b d
    let J := sectionDet R a d
    let D := determinant (liftImage B R a b d) b
    Γ ⊢[PRAAx] integerRect V d b ⋏ matEq (matMul R V a d b) (zeroMat a b) a b ⋏
      matEq (matMul (ratInv F b) F b b b) (identityMat b) b b ⋏ nonzero J ⋏
      rationalEq (scalarAbs (determinant (vcatMat R B a b d) d))
        (multiply (scalarAbs J) (scalarAbs D)) ⋏
      rationalEq (disc H F b b) (multiply (multiply D D) (determinant H b)) := by
  intro V F J D
  ipra_rcases lift_basis dim nz as ⟨iv,ker,unit⟩
  ipra_rcases lift_rank dim nz ker unit as ⟨nj,nd,prod⟩
  have gram := lift_gram bal ker nh nd
  exact .andI iv (.andI ker (.andI (ratInv_mul_left F b gram.andE₁)
    (.andI nj (.andI prod gram.andE₂))))

#print axioms lift_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph
