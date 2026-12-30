import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentGap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampleReader
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedKernelGap

/-! # Rank from bounds on sampled kernel columns

The precision requirement uses the number of samples, the size
of the reader, and the error in the approximate left inverse.
The height of the kernel is fixed by J alone. With an exact left
inverse no height term enters the requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra

open RationalEntryHeight (height subst_height)
open RationalFullRankSolver (fullColumns)
open RationalIdempotentBasis (rank rank_bound_of_small_entries kernel_idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H Z J m b k a B D T : PTm n}

def cost (J m b k a B D : PTm n) :=
  m*(B*a) + k*(D*height (kernel J b k) k k)

def readerTest (H Z J m b k a B D T : PTm n) :=
  smallEntries H k m a one ⋏
    smallEntries (matSub (identityMat k) (matMul H Z k m k) k k) k k D T ⋏
      lt (cost J m b k a B D) T

ipra_subst cost [PTm.subst_add,PTm.subst_mul,subst_height,subst_kernel]
ipra_subst readerTest [subst_smallEntries,subst_matSub,subst_matMul,subst_identityMat,subst_cost]

theorem sampled_rank (ht : Γ ⊢[PRAAx] le one T)
    (hh : Γ ⊢[PRAAx] smallEntries H k m a one)
    (hz : Γ ⊢[PRAAx] smallEntries (matMul Z (kernel J b k) m k k) m k B T)
    (near : Γ ⊢[PRAAx] smallEntries (matSub (identityMat k) (matMul H Z k m k) k k) k k D T) :
    Γ ⊢[PRAAx] le (T * rank (kernel J b k) k) (k*cost J m b k a B D) :=
  rank_bound_of_small_entries (kernel_idempotent J b k) ht (read_samples ht hh hz near)

theorem precision (test : Γ ⊢[PRAAx] readerTest H Z J m b k a B D T) :
    Γ ⊢[PRAAx] le one T :=
  le_trans (Common.one_le_succ _) test.andE₂.andE₂

theorem full_of_samples (test : Γ ⊢[PRAAx] readerTest H Z J m b k a B D T)
    (hz : Γ ⊢[PRAAx] smallEntries (matMul Z (kernel J b k) m k k) m k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_small_diagonal test.andE₂.andE₂ (smallDiagonal_of_entries
    (read_samples (precision test) test.andE₁ hz test.andE₂.andE₁))

theorem full_of_exact_reader (ht : Γ ⊢[PRAAx] lt (m*(B*a)) T)
    (hh : Γ ⊢[PRAAx] smallEntries H k m a one)
    (hz : Γ ⊢[PRAAx] smallEntries (matMul Z (kernel J b k) m k k) m k B T)
    (left : Γ ⊢[PRAAx] matEq (matMul H Z k m k) (identityMat k) k k) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_small_diagonal ht (smallDiagonal_of_entries
    (read_samples_exact (le_trans (Common.one_le_succ _) ht) hh hz left))

#print axioms sampled_rank
#print axioms precision
#print axioms full_of_samples
#print axioms full_of_exact_reader

end LeanProofs.IPRA.Analysis.RationalInnerInverse
