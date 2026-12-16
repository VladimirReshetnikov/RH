import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridBlocks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalAdjointBlocks

/-! # Integrality of an assembled grid of integral blocks -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow subst_integerMatrix)
open RationalIntegralBlocks (integerRect integerBlocks integer_at integer_of_blocks)
open RationalKroneckerProduct (kron_lt_mul)
open RationalMatrixAlgebra (denominatorOf_congr)
open RationalSupMetric (subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N b x i j k : PTm n}

def integralList (F : PTm 2) (N h x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N * Syn.shift N) ⟶
    integerMatrix (inst2 F (var 0) (Syn.shift x)) (Syn.shift h))

ipra_subst integralList [Syn.shift_subst,Syn.subst_shift,subst_integerMatrix,subst_inst2]

theorem integralList_at (h : Γ ⊢[PRAAx] integralList F N b x) (hk : Γ ⊢[PRAAx] lt k (N*N)) :
    Γ ⊢[PRAAx] integerMatrix (inst2 F k x) b := by
  ipra_elim h at k with [hk] using [integralList,subst_integerMatrix,subst_inst2]

theorem integral_block (h : Γ ⊢[PRAAx] integralList F N b x)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integerMatrix (blk (assemble F N b x) i j b) b := by
  unfold integerMatrix integerRow
  ipra_enter [ha,hb] with [h,hi,hj] using [subst_integralList,subst_assemble,subst_blk,subst_cell,
    subst_denominatorOf]
  exact (denominatorOf_congr (read_cell F _ _ hi hj ha hb)).eqTrans
    (integer_at (integralList_at h (kron_lt_mul hi hj)) ha hb)

theorem integral (h : Γ ⊢[PRAAx] integralList F N b x) :
    Γ ⊢[PRAAx] integerRect (assemble F N b x) (N*b) (N*b) := by
  apply integer_of_blocks
  unfold integerBlocks
  ipra_enter [hi,hj] with [h] using [subst_integralList,subst_assemble,subst_integerMatrix,subst_blk]
  exact integral_block h hi hj

#print axioms integral

end LeanProofs.IPRA.Analysis.RationalGrid
