import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPeakDecrease
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct

/-! # Rank by approximate recovery at finitely many maxima

Let Z be a separating family of samples and R a proposed recovery
of those samples from J. Test the error only on the computed
kernel columns of J. In each column only the row where the
sample has greatest absolute value needs to be checked. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open RationalArgmin (rationalLE)
open RationalFullRankSolver (fullColumns full_of_recovery)
open RationalInnerInverse (kernel subst_kernel agreement_of_adjustment factor_zero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Z J R m b k U L : PTm n}

def peakTest (Z J R m b k U L : PTm n) :=
  let K := kernel J b k
  let E := matSub Z (matMul R J m b k) m k
  decreases (matMul Z K m k k) (matMul E K m k k) m k U L

ipra_subst peakTest [subst_decreases,subst_matMul,subst_matSub,subst_kernel]

theorem recover_at_peaks (strict : Γ ⊢[PRAAx] neg (rationalLE U L))
    (test : Γ ⊢[PRAAx] peakTest Z J R m b k U L) :
    Γ ⊢[PRAAx] matEq (matMul Z (kernel J b k) m k k) (RationalBlockTriangular.zeroMat m k) m k := by
  have eq := agreement_of_adjustment
    (matEq_symm (matAdd_sub_cancel (Γ := Γ) Z (matMul R J m b k) m k))
  exact zero_of_decrease (wellFormedRect_matMul _ _ _ _ _) eq strict test

theorem full_of_peaks (hz : Γ ⊢[PRAAx] fullColumns Z m k)
    (strict : Γ ⊢[PRAAx] neg (rationalLE U L))
    (test : Γ ⊢[PRAAx] peakTest Z J R m b k U L) :
    Γ ⊢[PRAAx] fullColumns J b k :=
  full_of_recovery hz (factor_zero (recover_at_peaks strict test))

#print axioms recover_at_peaks
#print axioms full_of_peaks

end LeanProofs.IPRA.Analysis.RationalColumnPeak
