import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTransitionImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceImages
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameMoves

/-! # Compare two lifts through a common representative

Suppose A and V differ by standard columns and Y V and X A also
differ by standard columns. Then A and Y⁻¹ X A differ by a combination
of the two blocks of the source pair for Y. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (subMat vcatMat)
open RationalBlockTriangular (matAdd matAdd_assoc matAdd_congr_matEq matMul_hcat_vcat matNeg)
open RationalInnerInverse (compatible compatible_of_displacement kernel)
open PairedDiscriminants (FrameLift)
open RationalLocalExceptional (matMul_add_right)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSplitColumn (transition transition_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y X A V L R p h r d b : PTm n}

theorem pair_displacement
    (ny : Γ ⊢[PRAAx] nonzero (determinant Y d))
    (before : Γ ⊢[PRAAx] matEq A (matAdd (matMul (standardColumns p h r d) L d r b) V d b) d b)
    (after : Γ ⊢[PRAAx] matEq (matMul Y V d d b)
      (matAdd (matMul (standardColumns p h r d) R d r b) (matMul X A d d b) d b) d b) :
    Γ ⊢[PRAAx] matEq A (matAdd (matMul (sourcePair Y p h r d) (vcatMat L R r r b) d (r+r) b)
      (matMul (transition Y X d) A d d b) d b) d b := by
  let Z := matNeg (subMat (sourceColumns Y p h r d) zero zero d r) d r
  let T := transition Y X d
  let B := matAdd (matMul Z R d r b) (matMul T A d d b) d b
  have eq : Γ ⊢[PRAAx] matEq (matMul Y B d d b) (matMul Y V d d b) d b := by
    have first := matEq_trans (matEq_symm (matMul_assoc Y Z R d d r b))
      (matMul_congr_left R d r b (restore_standard p h r ny))
    have second := matEq_trans (matEq_symm (matMul_assoc Y T A d d d b))
      (matMul_congr_left A d d b (transition_right X ny))
    exact matEq_trans (matMul_add_right Y _ _ d d b)
      (matEq_trans (matAdd_congr_matEq first second) (matEq_symm after))
  have undo (W : PTm n) := matEq_trans (matEq_symm (matMul_assoc (ratInv Y d) Y W d d d b))
    (matEq_trans (matMul_congr_left W d d b (ratInv_mul_left Y d ny)) (matMul_id_left W d b))
  have back := matEq_trans (matEq_symm (undo V))
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm eq)) (undo B))
  exact matEq_trans before (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) back)
    (matEq_trans (matEq_symm (matAdd_assoc _ _ _ d b))
      (matAdd_congr_matEq (matEq_symm (matMul_hcat_vcat _ _ L R d r r b)) (matEq_refl _ _ _))))

theorem compatible_of_representative {x y : FrameLift n} {M C F U t : PTm n}
    (hm : Γ ⊢[PRAAx] le one M)
    (left : Γ ⊢[PRAAx] x.reduced C M d)
    (right : Γ ⊢[PRAAx] y.reduced C M d)
    (rep : let K := kernel (matMul F U t d b) t b
           let W := matMul U K d b b
           let S := standardColumns p h r d
           Γ ⊢[PRAAx] matEq W (matAdd (matMul S L d r b) V d b) d b ⋏
             matEq (matMul y.matrix V d d b)
               (matAdd (matMul S R d r b) (matMul x.matrix W d d b) d b) d b) :
    Γ ⊢[PRAAx] compatible (matMul (y.quotient x d) U d d b) (sourcePair y.matrix p h r d)
      (matMul F U t d b) d (r+r) t b := by
  have step := (FrameLift.change F t right left).andE₂.andE₂
  exact compatible_of_displacement (W := vcatMat L R r r b) hm step
    (pair_displacement right.andE₁ rep.andE₁ rep.andE₂)

#print axioms compatible_of_representative
#print axioms pair_displacement

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
