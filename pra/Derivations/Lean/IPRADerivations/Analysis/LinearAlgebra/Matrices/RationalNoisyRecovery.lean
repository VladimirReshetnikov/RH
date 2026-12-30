import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairedBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement

/-! # Recovery from noisy real or complex samples

A reconstruction from J is zero on its kernel. Thus the residual
agrees with the samples there. Bounds at one significant sample in
each column now give full rank, with errors on both the reconstruction
and the reader of the sample coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1610000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open RationalFullRankSolver (fullColumns)
open RationalInnerInverse (kernel subst_kernel agreement_of_adjustment readerTest precision
  full_of_samples)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J Z R H m b k B T a D : PTm n}

def samples (Z J m b k : PTm n) := matMul Z (kernel J b k) m k k

def residual (Z J R m b k : PTm n) :=
  samples (matSub Z (matMul R J m b k) m k) J m b k

def complexTest (Z J R m b k B T : PTm n) :=
  pairedTolerances (samples Z J (m*two) b k) (residual Z J R (m*two) b k) m k B T

ipra_subst samples [subst_matMul,subst_kernel]
ipra_subst residual [subst_samples,subst_matMul,subst_matSub]
ipra_subst complexTest [subst_pairedTolerances,subst_samples,subst_residual,
  PTm.subst_mul,InductTactics.subst_two]

theorem agree (Z J R m b k : PTm n) :
    Γ ⊢[PRAAx] matEq (samples Z J m b k) (residual Z J R m b k) m k :=
  agreement_of_adjustment (matEq_symm (matAdd_sub_cancel Z (matMul R J m b k) m k))

theorem full_of_real_samples (reader : Γ ⊢[PRAAx] readerTest H Z J m b k a B D T)
    (test : Γ ⊢[PRAAx] tolerances (samples Z J m b k) (residual Z J R m b k) m k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_samples reader (small_of_tolerances (precision reader) (agree Z J R m b k) test)

theorem full_of_complex_samples (reader : Γ ⊢[PRAAx] readerTest H Z J (m*two) b k a B D T)
    (test : Γ ⊢[PRAAx] complexTest Z J R m b k B T) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_samples reader (small_of_paired (precision reader) (agree Z J R (m*two) b k) test)

#print axioms agree
#print axioms full_of_real_samples
#print axioms full_of_complex_samples

end LeanProofs.IPRA.Analysis.RationalColumnPeak
