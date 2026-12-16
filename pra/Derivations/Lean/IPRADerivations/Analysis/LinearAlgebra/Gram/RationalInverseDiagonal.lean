import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalHadamardCap
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricGramOrder
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Bounding inverse diagonal entries using dual columns

For Xᵀ H J = I and T = Xᵀ H X, the residual J − X T⁻¹ is orthogonal to X.
Its Gram matrix is Jᵀ H J − T⁻¹. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd matAdd_comm matMul_zero_left matMul_zero_right
  matAdd_zero_right zeroMat transpose_identityMat transpose_vcatMat matMul_hcat_vcat
  matAdd_congr_matEq)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric matSub
  matMul_sub_right matSub_congr_matEq matSub_self matSub_zero_right matAdd_sub_cancel)
open RationalMetricPairing (pairing)
open RationalOrthogonalSplit (cross_symm)
open RationalPairedBlocks (pairing_swap)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H T X J m h : PTm n}

private theorem pair_sub (H E J X U m h : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing H E (matSub J (matMul X U m h h) m h) m h)
      (matSub (pairing H E J m h) (matMul (pairing H E X m h) U h h h) h h) h h :=
  matEq_trans (matMul_sub_right _ J _ h m h) (matSub_congr_matEq (matEq_refl _ h h)
    (matEq_symm (matMul_assoc _ X U h m h h)))

theorem inverse_diag_le (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T h))
    (gx : Γ ⊢[PRAAx] matEq (metricGram H X m h) T h h)
    (dual : Γ ⊢[PRAAx] matEq (pairing H X J m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] diagLe (ratInv T h) (metricGram H J m h) h := by
  let U := ratInv T h
  let R := matSub J (matMul X U m h h) m h
  have unit := matEq_trans (matMul_congr_left U h h h gx) (ratInv_mul_right T h nz)
  have orth := matEq_trans (pair_sub H X J X U m h)
    (matEq_trans (matSub_congr_matEq dual unit) (matSub_self _ h h))
  have rev := cross_symm H X R m h h sh orth
  have zero := matEq_trans (matMul_congr_left U h h h rev) (matMul_zero_left h h h U)
  have rr := matEq_trans (pair_sub H R J X U m h)
    (matEq_trans (matSub_congr_matEq (matEq_refl _ h h) zero) (matSub_zero_right _ h h))
  have jr := matEq_trans (pairing_swap H R J m h sh)
    (matEq_trans (transpose_congr_matEq (matEq_symm rr))
      (symmetric_to_matEq_transpose (metricGram_symmetric H R m h sh)))
  have jx := matEq_trans (pairing_swap H X J m h sh)
    (matEq_trans (transpose_congr_matEq dual) (transpose_identityMat h))
  have proj := matEq_trans (matMul_congr_left U h h h jx) (matMul_id_left U h h)
  have gram := matEq_trans (matEq_symm jr) (matEq_trans (pair_sub H J J X U m h)
    (matSub_congr_matEq (matEq_refl _ h h) proj))
  refine diagLe_of_gram_add H R m U _ h sh ph ?_
  exact matEq_trans (matAdd_comm _ _ h h)
    (matEq_trans (matAdd_congr_matEq gram (matEq_refl U h h)) (matAdd_sub_cancel _ _ h h))

theorem inverse_diagonal (sh : Γ ⊢[PRAAx] symmetric H m) (ph : Γ ⊢[PRAAx] positivePivots H m)
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (gx : Γ ⊢[PRAAx] matEq (metricGram H X m h) T h h)
    (gj : Γ ⊢[PRAAx] matEq (metricGram H J m h) (identityMat h) h h)
    (dual : Γ ⊢[PRAAx] matEq (matMul (matMul (transpose X m h) H h m m) J h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h :=
  diagLe_congr (matEq_refl _ h h) gj (inverse_diag_le sh ph (symmetric_positive_nonzero T h st pt) gx dual)

private theorem graph_pairing (B C a h : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (identityMat (h+a)) (vcatMat (identityMat h) B h a h)
      (vcatMat (identityMat h) C h a h) (h+a) h)
      (matAdd (identityMat h) (matMul (transpose B a h) C h a h) h h) h h := by
  have rows := matEq_trans (matMul_id_right (Γ := Γ) _ h (h+a))
    (transpose_vcatMat (identityMat h) B h a h)
  have unit := matEq_trans (matMul_id_right (Γ := Γ) _ h h) (transpose_identityMat h)
  exact matEq_trans (matMul_congr_left _ h (h+a) h rows)
    (matEq_trans (matMul_hcat_vcat _ _ _ _ h h a h)
      (matAdd_congr_matEq unit (matEq_refl _ h h)))

private theorem graph_dual (B a h : PTm n) :
    Γ ⊢[PRAAx] matEq (pairing (identityMat (h+a)) (vcatMat (identityMat h) B h a h)
      (vcatMat (identityMat h) (zeroMat a h) h a h) (h+a) h) (identityMat h) h h :=
  matEq_trans (graph_pairing B _ a h) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ h h) (matMul_zero_right h a h _)) (matAdd_zero_right _ h h))

theorem inverse_diagonal_of_graph {B a : PTm n}
    (st : Γ ⊢[PRAAx] symmetric T h) (pt : Γ ⊢[PRAAx] positivePivots T h)
    (eq : Γ ⊢[PRAAx] matEq T (matAdd (identityMat h) (matMul (transpose B a h) B h a h) h h) h h) :
    Γ ⊢[PRAAx] diagLe (ratInv T h) (identityMat h) h :=
  inverse_diagonal (RationalIdentityMetric.sym _) (RationalIdentityMetric.pivots _) st pt
    (matEq_trans (graph_pairing B B a h) (matEq_symm eq))
    (graph_dual (zeroMat a h) a h) (graph_dual B a h)

#print axioms inverse_diagonal_of_graph
#print axioms inverse_diag_le
#print axioms inverse_diagonal

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
