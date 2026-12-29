import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockMonic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Core.Chain

/-! # Transport of a monic polynomial in a block operator

Use the same coefficient column on both spaces. Each coefficient acts
by a repeated diagonal block, so algebra-linear intertwiners preserve
the lower terms as well as the leading power. The two spaces may have
different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockRank (reg_commute)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matMul_zero_left matMul_zero_right)
open RationalCyclicAction (power_intertwine)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a C T S Y m r h d i : PTm n}

theorem lower_block (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (lower T C m h i) := by
  ipra_binduct_upto i using [subst_isBlockAlgMat,subst_lower]
  · exact isBlockAlgMat_congr_matEq (matEq_symm (lower_zero T C m h))
      (isBlockAlgMat_zero E a m m h)
  ipra_step [ih,hj] with [alg,hc,ht,hi] using [subst_isCommRatAlg,subst_isBlockAlgMat,subst_lower]
  ipra_scope j sh Δ shifting [T,C,m,h]
  have reg := isBlockAlgMat_at (r := j) (c := zero) hc (le_trans hj hi) (le_refl one)
  have scalar := isBlockAlgMat_matKron (identityMat m') _ _ _ m' m' _ reg
  exact isBlockAlgMat_congr_matEq (matEq_symm (lower_succ T' C' m' h' j))
    (isBlockAlgMat_add ih (isBlockAlgMat_matMul alg.andE₁ (power_block j alg.andE₁ ht) scalar))

theorem monic_block (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (ht : Γ ⊢[PRAAx] isBlockAlgMat E a m m h T) :
    Γ ⊢[PRAAx] isBlockAlgMat E a m m h (monic T C m h d) :=
  isBlockAlgMat_add (power_block d alg.andE₁ ht) (lower_block alg hc ht (le_refl d))

private theorem sum_intertwine {A B U V : PTm n}
    (p : Γ ⊢[PRAAx] matEq (matMul Y A r m m) (matMul U Y r r m) r m)
    (q : Γ ⊢[PRAAx] matEq (matMul Y B r m m) (matMul V Y r r m) r m) :
    Γ ⊢[PRAAx] matEq (matMul Y (matAdd A B m m) r m m)
      (matMul (matAdd U V r r) Y r r m) r m :=
  ipra_chain matEq_trans [matMul_add_right Y A B r m m,matAdd_congr_matEq p q,
    matEq_symm (matMul_add_left U V Y r r m)]

private theorem product_intertwine {A B U V : PTm n}
    (p : Γ ⊢[PRAAx] matEq (matMul Y A r m m) (matMul U Y r r m) r m)
    (q : Γ ⊢[PRAAx] matEq (matMul Y B r m m) (matMul V Y r r m) r m) :
    Γ ⊢[PRAAx] matEq (matMul Y (matMul A B m m m) r m m)
      (matMul (matMul U V r r r) Y r r m) r m :=
  ipra_chain matEq_trans [matMul_replace_left B m p,matMul_replace_right U r q,
    matEq_symm (matMul_assoc U V Y r r r m)]

theorem lower_intertwine (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a r m h Y)
    (eq : Γ ⊢[PRAAx] matEq (matMul Y T (r*h) (m*h) (m*h))
      (matMul S Y (r*h) (r*h) (m*h)) (r*h) (m*h))
    (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] matEq (matMul Y (lower T C m h i) (r*h) (m*h) (m*h))
      (matMul (lower S C r h i) Y (r*h) (r*h) (m*h)) (r*h) (m*h) := by
  ipra_binduct_upto i using [subst_matEq,subst_matMul,subst_lower]
  · exact ipra_chain matEq_trans [
      matMul_congr_right Y (r*h) (m*h) (m*h) (lower_zero T C m h),
      matMul_zero_right _ _ _ _,matEq_symm (matMul_zero_left _ _ _ _),
      matMul_congr_left Y (r*h) (r*h) (m*h) (matEq_symm (lower_zero S C r h))]
  ipra_step [ih,hj] with [alg,hc,hy,eq,hi] using [subst_isCommRatAlg,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_lower]
  ipra_scope j sh Δ shifting [T,S,Y,C,m,r,h]
  have reg := isBlockAlgMat_at (r := j) (c := zero) hc (le_trans hj hi) (le_refl one)
  have last := product_intertwine (matEq_symm (power_intertwine j (matEq_symm eq)))
    (matEq_symm (reg_commute alg reg hy))
  exact ipra_chain matEq_trans [
    matMul_congr_right Y' (r'*h') (m'*h') (m'*h') (lower_succ T' C' m' h' j),
    sum_intertwine ih last,
    matMul_congr_left Y' (r'*h') (r'*h') (m'*h') (matEq_symm (lower_succ S' C' r' h' j))]

theorem monic_intertwine (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a d one h C)
    (hy : Γ ⊢[PRAAx] isBlockAlgMat E a r m h Y)
    (eq : Γ ⊢[PRAAx] matEq (matMul Y T (r*h) (m*h) (m*h))
      (matMul S Y (r*h) (r*h) (m*h)) (r*h) (m*h)) :
    Γ ⊢[PRAAx] matEq (matMul Y (monic T C m h d) (r*h) (m*h) (m*h))
      (matMul (monic S C r h d) Y (r*h) (r*h) (m*h)) (r*h) (m*h) :=
  sum_intertwine (matEq_symm (power_intertwine d (matEq_symm eq)))
    (lower_intertwine alg hc hy eq (le_refl d))

#print axioms lower_block
#print axioms monic_block
#print axioms lower_intertwine
#print axioms monic_intertwine

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
