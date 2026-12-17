import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridBlocksIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPurePermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPermutationSum

/-! # Integral block operators from maps of a finite set

Writing the target index of each block in a table makes the action on
inclusions explicit. Its matrix is integral even for repeated targets. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (range)
open GaussianRationalPermutationSum (boundedRange subst_boundedRange range_at)
open RationalBlockRank (selector)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalGrid (integralList)
open RationalIntegralBlocks (integerRect integer_identity integer_zero)
open RationalKroneckerProduct (lt_factor_right)
open RationalMatrixAlgebra
open private sparseBody body_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSparseAction

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm 2} {N j z : PTm n}

private theorem block_integer (a m : PTm n) (hj : Γ ⊢[PRAAx] lt j (N*N)) :
    Γ ⊢[PRAAx] integerMatrix
      (inst2 sparseBody j (pairT (pairT a (units m N)) (pairT m N))) m := by
  have valid := (div_mod_at (x := j) (lt_factor_right hj)).andE₂
  ipra_rw [body_at,units_at m valid] using [subst_integerMatrix,subst_condVal]
  ipra_cases eq_or_ne (quo j N) (entry a (rem j N)) as [eq,ne]
  · ipra_rw [condVal_one (isEq_of_eq eq)] using [subst_integerMatrix]
    exact integer_identity _
  · ipra_rw [condVal_zero (isEq_of_ne ne)] using [subst_integerMatrix]
    exact integer_zero _ _

theorem permute_integer (a m N : PTm n) :
    Γ ⊢[PRAAx] integerRect (permute a m N) (N*m) (N*m) := by
  apply RationalGrid.integral
  unfold integralList
  ipra_enter [hj] using [subst_integerMatrix,subst_inst2,subst_units]
  exact block_integer _ _ hj

theorem sequence_range (h : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] range (sequence p N z) N := by
  unfold range
  ipra_enter [hj] with [h] using [subst_boundedRange,subst_entry,subst_sequence]
  exact lt_congr (sequence_decode _ hj).eqSymm (.eqRefl _) (range_at p _ _ _ h hj)

theorem permute_selector (m : PTm n) (h : Γ ⊢[PRAAx] boundedRange p N z)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (matMul (permute (sequence p N z) m N) (selector N m j) (N*m) (N*m) m)
      (selector N m (inst2 p j z)) (N*m) m := by
  refine matEq_trans (taggedAction_at (permute_tagged m (sequence_range h)) hj).andE₂ ?_
  ipra_rw [sequence_decode p (x := z) hj,units_at m hj] using [subst_matEq,subst_matMul,
    RationalBlockRank.subst_selector]
  exact matMul_id_right _ _ _

#print axioms permute_integer
#print axioms permute_selector

end LeanProofs.IPRA.Analysis.RationalBlockProjection
