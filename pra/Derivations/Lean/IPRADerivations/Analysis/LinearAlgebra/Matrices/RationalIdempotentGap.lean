import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixGap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZero
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalNaturalCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformTermBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedMagnitude
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws

/-! # A dimension bound for a small idempotent

The trace is the rank. Bounding the diagonal by B/T therefore gives
T times the rank at most kB. For the projector onto a kernel, this
allows the precision of the rank test to depend only on the number
of columns and the error bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1720000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalIdempotentBasis

open_ipra

open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalArithmetic (multiply multiply_monotone subst_multiply)
open RationalBlockTriangular (zeroMat)
open RationalClearedSums (uniform_sum_le)
open RationalFiniteSum (term subst_term)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalGaussianEmbedding (embedded_upper)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (idempotent zero_of_selected_rank)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace diagSumBody inst2_diagSumBody
  idempotent_complement matEq_of_matSub_zero)
open RationalNaturalFractions (clear_normalize)
open RationalOrderLaws (le_of_natCode_le)
open RationalSignedInteger (natCode subst_natCode natCode_nonnegative normalize_one natCode_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A J b k B T : PTm n}

theorem rank_bound_of_small_entries (ha : Γ ⊢[PRAAx] idempotent A k)
    (ht : Γ ⊢[PRAAx] le one T) (h : Γ ⊢[PRAAx] smallEntries A k k B T) :
    Γ ⊢[PRAAx] le (T * rank A k) (k*B) := by
  have tr : Γ ⊢[PRAAx] rationalLE (multiply (natCode T) (matTrace A k)) (natCode (k*B)) := by
    apply uniform_sum_le (F := diagSumBody) (x := A)
    ipra_enter [hi] with [ht,h] using [subst_rationalLE,subst_multiply,subst_natCode,
      subst_term,subst_smallEntries]
    simp only [term,inst2_diagSumBody]
    have cap := embedded_upper ht (smallEntries_at h hi hi)
    exact rationalLE_congr (.eqRefl _) ((clear_normalize _ ht).eqTrans (normalize_one _).eqSymm)
      (multiply_monotone _ _ _ (natCode_nonnegative _) cap)
  have e := (multiply_congr (.eqRefl (natCode T)) (trace ha)).eqTrans (natCode_multiply _ _)
  exact le_of_natCode_le (rationalLE_congr e (.eqRefl _) tr)

theorem zero_of_small_entries (ha : Γ ⊢[PRAAx] idempotent A k)
    (ht : Γ ⊢[PRAAx] lt (k*B) T) (h : Γ ⊢[PRAAx] smallEntries A k k B T) :
    Γ ⊢[PRAAx] matEq A (zeroMat k k) k k := by
  have r := rank_bound_of_small_entries ha (le_trans (Common.one_le_succ _) ht) h
  have hlt := lt_congr (.eqRefl _) (Common.mul_one_right T).eqSymm (lt_of_le_of_lt r ht)
  exact zero_of_selected_rank (W := A) (sym k) (pivots k)
    (Order.eq_zero_of_lt_one (Order.lt_of_mul_lt_mul_left hlt))

open RationalInnerInverse (kernel inverse inner)

theorem kernel_idempotent (J b k : PTm n) :
    Γ ⊢[PRAAx] idempotent (kernel J b k) k := by
  let D := inverse J b k
  exact (idempotent_complement (matEq_trans (matMul_assoc D J (matMul D J k b k) k b k k)
    (matMul_congr_right D k b k (inner J b k)))).andE₁

theorem full_of_small_kernel (ht : Γ ⊢[PRAAx] lt (k*B) T)
    (h : Γ ⊢[PRAAx] smallEntries (kernel J b k) k k B T) :
    Γ ⊢[PRAAx] fullColumns J b k := by
  have z := RationalIdempotentBasis.zero_of_small_entries (kernel_idempotent J b k) ht h
  exact full_of_left_inverse (R := inverse J b k) (matEq_symm (matEq_of_matSub_zero z))

#print axioms rank_bound_of_small_entries
#print axioms zero_of_small_entries
#print axioms kernel_idempotent
#print axioms full_of_small_kernel

end LeanProofs.IPRA.Analysis.RationalIdempotentBasis
