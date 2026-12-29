import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockKrylov
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices

/-! # A monic operator from a block Krylov relation

The column C stores the coefficients below the leading term, in
ascending order. Each acts on the entire space by a repeated diagonal
block. On a single algebra-linear column V the same computation is
a multiplication of the Krylov matrix by C. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalBlockKrylov

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_at)
open RationalBlockMatrices (subMat subst_subMat subst_hcatMat)
open RationalBlockRank (reg_commute_column)
open RationalBlockSchur (blk subst_blk)
open RationalBlockTriangular (zeroMat matAdd subst_matAdd matAdd_congr_matEq matMul_hcat_vcat
  matMul_zero_left)
open RationalCyclicAction (power subst_power)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalOrthogonalBasis (subMat_full)
open RationalStarAlgebraTraceForm (isCommRatAlg subst_isCommRatAlg blockMetric subst_blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a V C m h i s : PTm n}

private def term : PTm 2 :=
  let T := fstT (fstT (var 1))
  let C := sndT (fstT (var 1))
  let m := fstT (sndT (var 1))
  let h := sndT (sndT (var 1))
  let b := m*h
  matMul (power T b (var 0)) (blockMetric (blk C (var 0) zero h) m h) b b b

def lower (T C m h i : PTm n) :=
  matSum term i (pairT (pairT T C) (pairT m h)) (m*h)

def monic (T C m h s : PTm n) :=
  matAdd (power T (m*h) s) (lower T C m h s) (m*h) (m*h)

ipra_subst lower [subst_matSum,subst_pairT]
ipra_subst monic [subst_matAdd,subst_power,subst_lower]

private theorem term_at (T C m h i : PTm n) :
    Γ ⊢[PRAAx] inst2 term i (pairT (pairT T C) (pairT m h)) ≐
      matMul (power T (m*h) i) (blockMetric (blk C i zero h) m h) (m*h) (m*h) (m*h) := by
  ipra_eval! [term,subst_matMul,subst_power,subst_blockMetric,subst_blk,PTm.subst_mul]

theorem lower_zero (T C m h : PTm n) :
    Γ ⊢[PRAAx] matEq (lower T C m h zero) (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  matSum_zero term (pairT (pairT T C) (pairT m h)) (m*h)

theorem lower_succ (T C m h i : PTm n) :
    Γ ⊢[PRAAx] matEq (lower T C m h (succ i))
      (matAdd (lower T C m h i)
        (matMul (power T (m*h) i) (blockMetric (blk C i zero h) m h) (m*h) (m*h) (m*h))
        (m*h) (m*h)) (m*h) (m*h) :=
  matEq_trans (matSum_succ term i (pairT (pairT T C) (pairT m h)) (m*h))
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_of_eq (term_at T C m h i)))

theorem orbit_apply_succ (T V C b h i : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (orbit T V b h (succ i)) (subMat C zero zero (succ i*h) h) b (succ i*h) h)
      (matAdd (matMul (orbit T V b h i) (subMat C zero zero (i*h) h) b (i*h) h)
        (matMul (iterate T V b h i) (blk C i zero h) b h h) b h) b h := by
  unfold blk
  ipra_rw [orbit_succ,succ_mul,zero_mul] using
    [subst_matEq,subst_matMul,subst_matAdd,subst_subMat,subst_hcatMat]
  exact ipra_chain matEq_trans [
    matMul_congr_right _ b (i*h+h) h (subMat_full C (i*h+h) h),
    matMul_congr_right _ b (i*h+h) h (matEq_vcat_subMat C (i*h) h h),
    matMul_hcat_vcat _ _ _ _ b (i*h) h h]

theorem lower_action (T : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a s one h C)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) (hi : Γ ⊢[PRAAx] le i s) :
    Γ ⊢[PRAAx] matEq (matMul (lower T C m h i) V (m*h) (m*h) h)
      (matMul (orbit T V (m*h) h i) (subMat C zero zero (i*h) h) (m*h) (i*h) h) (m*h) h := by
  ipra_binduct_upto i using [subst_matEq,subst_matMul,subst_lower,subst_orbit,subst_subMat]
  · ipra_rw [orbit_zero,zero_mul] using [subst_matEq,subst_matMul,subst_subMat]
    exact ipra_chain matEq_trans [
      matMul_congr_left V (m*h) (m*h) h (lower_zero T C m h),
      matMul_zero_left _ _ _ _,matEq_symm (matMul_zero_left _ _ _ _)]
  ipra_step [ih,hj] with [alg,hc,hv,hi] using [subst_isCommRatAlg,subst_isBlockAlgMat,
    subst_matEq,subst_matMul,subst_lower,subst_orbit,subst_subMat]
  ipra_scope j sh Δ shifting [T,V,C,m,h]
  let b := m'*h'
  have move := reg_commute_column alg (isBlockAlgMat_at (r := j) hc (le_trans hj hi) (le_refl one)) hv
  have last := matEq_trans (matMul_replace_right (power T' b j) b move)
    (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
  exact ipra_chain matEq_trans [
    matMul_congr_left V' b b h' (lower_succ T' C' m' h' j),
    matMul_add_left _ _ _ b b h',matAdd_congr_matEq ih last,
    matEq_symm (orbit_apply_succ T' V' C' b h' j)]

theorem monic_action (T : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (hc : Γ ⊢[PRAAx] isBlockAlgMat E a s one h C)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat E a m one h V) :
    Γ ⊢[PRAAx] matEq (matMul (monic T C m h s) V (m*h) (m*h) h)
      (matAdd (iterate T V (m*h) h s)
        (matMul (orbit T V (m*h) h s) C (m*h) (s*h) h) (m*h) h) (m*h) h :=
  matEq_trans (matMul_add_left (power T (m*h) s) (lower T C m h s) V (m*h) (m*h) h)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_trans (lower_action T alg hc hv (le_refl s))
      (matMul_congr_right _ (m*h) (s*h) h (subMat_full C (s*h) h))))

#print axioms lower_zero
#print axioms lower_succ
#print axioms orbit_apply_succ
#print axioms lower_action
#print axioms monic_action

end LeanProofs.IPRA.Analysis.RationalBlockKrylov
