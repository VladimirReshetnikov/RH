import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Positive pivots of direct sums and sums

The Schur complement of the first summand is the second summand.
Restricting a direct sum to the diagonal then gives ordinary addition. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockPartitions (block_rows interchange top upper)
open RationalBlockSchur (blockSchur)
open RationalBlockTriangular (matAdd matAdd_congr_matEq zeroMat matMul_zero_right)
open RationalLiftChainExchange (metricGram_id_basis)
open RationalLocalDefect (matEq_subMat matEq_subMat_vcat_top matEq_subMat_vcat_bot)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_zero_right matSub_congr_matEq)
open RationalOrthogonalBasis (positivePivots_bordered_mp positivePivots_congr_matEq
  positivePivots_metricGram_of_leftInv)
open RationalSymmetricFactorization (symmetric positivePivots)
open private matEq_subMat_hcat_left_gen matEq_subMat_hcat_right_gen from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B p q : PTm n}

theorem positive_block (sa : Γ ⊢[PRAAx] symmetric A p) (pa : Γ ⊢[PRAAx] positivePivots A p)
    (sb : Γ ⊢[PRAAx] symmetric B q) (pb : Γ ⊢[PRAAx] positivePivots B q) :
    Γ ⊢[PRAAx] positivePivots (blockDiagMat A B p q) (p+q) := by
  let X := vcatMat A (zeroMat q p) p q p
  let Y := vcatMat (zeroMat p q) B p q q
  have cols := matEq_trans (block_rows (Γ := Γ) A B p q)
    (matEq_symm (interchange _ _ _ _ p q p q))
  have first : Γ ⊢[PRAAx] le (zero+p) (p+q) := le_congr (zero_add p).eqSymm (.eqRefl _) (le_add_right p q)
  have last := le_refl (Γ := Γ) (p+q)
  have tl := matEq_trans (matEq_subMat first first cols) (matEq_trans
    (matEq_subMat_hcat_left_gen X Y zero p (p+q) p q first) (matEq_subMat_vcat_top _ _ p q p))
  have tr := matEq_trans (matEq_subMat first last cols) (matEq_trans
    (matEq_subMat_hcat_right_gen X Y zero p (p+q) p q first) (matEq_subMat_vcat_top _ _ p q q))
  have br := matEq_trans (matEq_subMat last last cols) (matEq_trans
    (matEq_subMat_hcat_right_gen X Y p q (p+q) p q last) (matEq_subMat_vcat_bot _ _ p q q))
  refine positivePivots_bordered_mp _ p q (symmetric_block A B p q sa sb)
    (positivePivots_congr_matEq (matEq_symm tl) pa) (positivePivots_congr_matEq (matEq_symm ?_) pb)
  unfold blockSchur
  exact matEq_trans (matSub_congr_matEq br (matEq_trans (matMul_congr_right _ q p q tr)
    (matMul_zero_right q p q _))) (matSub_zero_right B q q)

theorem positive_add (sa : Γ ⊢[PRAAx] symmetric A p) (pa : Γ ⊢[PRAAx] positivePivots A p)
    (sb : Γ ⊢[PRAAx] symmetric B p) (pb : Γ ⊢[PRAAx] positivePivots B p) :
    Γ ⊢[PRAAx] positivePivots (matAdd A B p p) p := by
  let I := identityMat p
  let V := vcatMat I I p p p
  have pos := positivePivots_metricGram_of_leftInv _ (upper p p) V (p+p) p
    (symmetric_block A B p p sa sb) (positive_block sa pa sb pb) (top I I p p p)
  exact positivePivots_congr_matEq (matEq_trans (cross_vcat A B I I I I p p p p)
    (matAdd_congr_matEq (metricGram_id_basis A p) (metricGram_id_basis B p))) pos

#print axioms positive_add

end LeanProofs.IPRA.Analysis.RationalBorderMetric
