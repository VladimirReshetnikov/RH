import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFractionalOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Reading a matrix from samples with an approximate left inverse

For samples ZK and a reader H, decompose K into H(ZK) and
(I−HZ)K. Both contributions retain the chosen denominator.
The height in the second term is that of K, fixed before
choosing the samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1210000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open RationalEntryHeight (height)
open RationalMatrixTraceAndProjectors (matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H Z K m k s a B D T : PTm n}

theorem read_samples (ht : Γ ⊢[PRAAx] le one T)
    (hh : Γ ⊢[PRAAx] smallEntries H k m a one)
    (hz : Γ ⊢[PRAAx] smallEntries (matMul Z K m k s) m s B T)
    (near : Γ ⊢[PRAAx] smallEntries (matSub (identityMat k) (matMul H Z k m k) k k) k k D T) :
    Γ ⊢[PRAAx] smallEntries K k s (m*(B*a) + k*(D*height K k s)) T := by
  have first := smallEntries_left_mul ht hh hz
  have second := smallEntries_mul ht near (smallEntries_height K k s)
  refine smallEntries_congr ?_ (smallEntries_add ht first second)
  ipra_mat_expr

theorem read_samples_exact (ht : Γ ⊢[PRAAx] le one T)
    (hh : Γ ⊢[PRAAx] smallEntries H k m a one)
    (hz : Γ ⊢[PRAAx] smallEntries (matMul Z K m k s) m s B T)
    (left : Γ ⊢[PRAAx] matEq (matMul H Z k m k) (identityMat k) k k) :
    Γ ⊢[PRAAx] smallEntries K k s (m*(B*a)) T := by
  refine smallEntries_congr ?_ (smallEntries_left_mul ht hh hz)
  exact matEq_trans (matEq_symm (matMul_assoc H Z K k m k s))
    (matEq_trans (matMul_congr_left K k k s left) (matMul_id_left K k s))

#print axioms read_samples
#print axioms read_samples_exact

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
