import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMonicQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNonzeroBlockColumn

/-! # A singular monic operator from a proper invariant subspace

Choose one nonzero block column of the projector P. All its iterates
remain in the image of P, so its first monic relation has degree at
most the field rank of P. The resulting operator has a nonzero kernel
on the original space. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalQuotientRemoval

open_ipra
open RationalBlockAlgebraDeterminant
open RationalBlockKrylov (degree subst_degree coeff subst_coeff orbit_block fixes_orbit annihilator)
open RationalBlockRank (count subst_count count_of_factor)
open RationalBlockTriangular (zeroMat matMul_zero_pair_right)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_id)
open RationalNonzeroBlockColumn (chosen subst_chosen chosen_block chosen_fixed chosen_nonzero)
open RationalOrthogonalBasis (natCode_inj)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a K P m h X V b k : PTm n}

theorem identity_quotient (alg : Γ ⊢[PRAAx] isRatAlg E a h) :
    Γ ⊢[PRAAx] quotient E a K (identityMat (m*h)) m h :=
  .andI (isBlockAlgMat_id E a m h alg) (.andI (matMul_id_left _ _ _) (matMul_id_right _ _ _))

theorem count_identity (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h) :
    Γ ⊢[PRAAx] count (identityMat (m*h)) m m h ≐ m := by
  have mem := isBlockAlgMat_id E a m h (isRatField_comm field).andE₁
  have tr := trace_count field mem (matMul_id_left _ _ _)
  exact Common.mul_cancel_eq (Common.pos_of_one_le hh)
    ((natCode_inj (rationalEq_of_eq (tr.eqSymm.eqTrans (matTrace_id _)))).eqTrans (mul_comm m h))

theorem singular_of_kernel (live : Γ ⊢[PRAAx] neg (matEq V (zeroMat b k) b k))
    (kill : Γ ⊢[PRAAx] matEq (matMul X V b b k) (zeroMat b k) b k) :
    Γ ⊢[PRAAx] neg (nonzero (determinant X b)) := by
  ipra_enter [nz] with [live,kill]
  have inv := ratInv_mul_left X b nz
  exact live.impE (ipra_chain matEq_trans [matEq_symm (matMul_id_left V b k),
    matMul_congr_left V b b k (matEq_symm inv),matMul_zero_pair_right _ b kill])

def invariantDegree (K P m h : PTm n) :=
  degree K (chosen P m m h) m h (count P m m h)

def invariantCoeff (K P m h : PTm n) :=
  coeff K (chosen P m m h) m h (invariantDegree K P m h)

ipra_subst invariantDegree [subst_degree,subst_chosen,subst_count]
ipra_subst invariantCoeff [subst_coeff,subst_chosen,subst_invariantDegree]

theorem invariant_monic (hh : Γ ⊢[PRAAx] le one h) (field : Γ ⊢[PRAAx] isRatField E a h)
    (hk : Γ ⊢[PRAAx] isBlockAlgMat E a m m h K)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a m m h P)
    (p : Γ ⊢[PRAAx] idempotent P (m*h))
    (stable : let b := m*h
      Γ ⊢[PRAAx] matEq (matMul P (matMul K P b b b) b b b) (matMul K P b b b) b b)
    (live : Γ ⊢[PRAAx] neg (matEq P (zeroMat (m*h) (m*h)) (m*h) (m*h)))
    (proper : Γ ⊢[PRAAx] neg (matEq P (identityMat (m*h)) (m*h) (m*h))) :
    let s := invariantDegree K P m h
    Γ ⊢[PRAAx] le one s ⋏ lt s m ⋏ singularMonic E a K (invariantCoeff K P m h) m h s := by
  let d := count P m m h
  have alg := (isRatField_comm field).andE₁
  have hv := chosen_block alg hp live
  have nz := chosen_nonzero live
  have fix := fixes_orbit (succ d) stable (chosen_fixed (u := m) (v := m) (h := h) p)
  have cap := count_of_factor hh field hp (orbit_block (succ d) alg hk hv) fix
  ipra_obtain ⟨pos,bound,hc,kill⟩ := annihilator hh field hk hv nz cap
  exact .andI pos (.andI (lt_of_le_of_lt bound (count_lt hh field hp p proper))
    (.andI hc (singular_of_kernel nz kill)))

#print axioms identity_quotient
#print axioms count_identity
#print axioms singular_of_kernel
#print axioms invariant_monic

end LeanProofs.IPRA.Analysis.RationalQuotientRemoval
