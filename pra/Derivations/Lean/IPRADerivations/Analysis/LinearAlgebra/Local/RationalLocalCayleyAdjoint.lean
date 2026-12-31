import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalCayleyQuotient
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCayley

/-! # Transporting both Cayley inverses to adjoints

Work over a nonsingular metric. Integrality of the adjoints is
supplied separately, so the metric can be singular modulo p. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalLocalCayley

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalCayley (adjoints)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub integralRect_matSub)
open RationalMatrixTranspose (transpose_congr_matEq transpose_identityMat)
open RationalMetricTraceInequalities (adjoint_pair_mul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p G A B V W m P Q S T : PTm n}

theorem inverse_adjoint (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (f : Γ ⊢[PRAAx] adjoints G A B m) (g : Γ ⊢[PRAAx] adjoints G V W m)
    (h : Γ ⊢[PRAAx] matEq (matMul A V m m m) (identityMat m) m m) :
    Γ ⊢[PRAAx] matEq (matMul W B m m m) (identityMat m) m m := by
  have e := matEq_trans (transpose_congr_matEq h) (transpose_identityMat m)
  apply cancel_left nz
  exact ipra_chain matEq_trans [adjoint_pair_mul (matEq_symm f) (matEq_symm g),
    matMul_congr_left G m m m e, matMul_id_left _ _ _, matEq_symm (matMul_id_right G m m)]

theorem unit_adjoint (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (f : Γ ⊢[PRAAx] adjoints G A B m) (g : Γ ⊢[PRAAx] adjoints G V W m)
    (ib : Γ ⊢[PRAAx] integralRect p B m m) (iw : Γ ⊢[PRAAx] integralRect p W m m)
    (u : Γ ⊢[PRAAx] unimodular p A V m) :
    Γ ⊢[PRAAx] unimodular p B W m :=
  .andI ib (.andI iw (.andI (inverse_adjoint nz g f u.andE₂.andE₂.andE₂)
    (inverse_adjoint nz f g u.andE₂.andE₂.andE₁)))

theorem adjoint_regular (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (f : Γ ⊢[PRAAx] adjoints G A B m)
    (g : Γ ⊢[PRAAx] adjoints G P S m) (k : Γ ⊢[PRAAx] adjoints G Q T m)
    (ib : Γ ⊢[PRAAx] integralRect p B m m)
    (is : Γ ⊢[PRAAx] integralRect p S m m) (it : Γ ⊢[PRAAx] integralRect p T m m)
    (u : Γ ⊢[PRAAx] regular p A P Q m) :
    Γ ⊢[PRAAx] regular p B S T m := by
  have id := integralRect_identityMat p m hp
  refine .andI ib (.andI
    (unit_adjoint nz ?_ g (integralRect_matAdd _ _ _ _ _ hp id ib) is u.andE₂.andE₁)
    (unit_adjoint nz ?_ k (integralRect_matSub hp id ib) it u.andE₂.andE₂))
  all_goals
    unfold adjoints at f ⊢
    ipra_mat_expr [f]

#print axioms inverse_adjoint
#print axioms unit_adjoint
#print axioms adjoint_regular

end LeanProofs.IPRA.Analysis.RationalLocalCayley
