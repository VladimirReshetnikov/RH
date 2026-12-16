import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalReindexedValues
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageMultiplication

/-! # A left multiplier and a permutation in a finite matrix sum -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum matSumCellBody matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalPermutationSum (permutes subst_permutes sum_values)
open RationalSignedPairing (moved moved_at)
open RationalMatrixAverages (factors factors_sum)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_reindex (F : PTm 2) (x s : PTm n) {p q : PTm 2} {N z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (matSum (moved p F) N (pairT z x) s) s s := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [perm] using [subst_permutes,subst_rationalEq,subst_cell,subst_matSum,subst_pairT]
  apply rationalEq_of_eq
  refine (matSum_at _ _ _ _ _ _ hi hj).eqTrans ?_
  refine Prf.eqTrans ?_ (matSum_at _ _ _ _ _ _ hi hj).eqSymm
  apply sum_values perm
  ipra_enter [_hk] using [subst_rationalEq,subst_inst2,subst_pairT]
  apply rationalEq_of_eq
  refine (matSumCellBody_at _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (matSumCellBody_at _ _ _ _ _).eqSymm
  ipra_rw [moved_at _ _ _ _ _] using [subst_cell]

def corresponds (F B p : PTm 2) (U s N x y z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    matEq (inst2 F (inst2 p (var 0) (Syn.shift z)) (Syn.shift x))
      (matMul (Syn.shift U) (inst2 B (var 0) (Syn.shift y)) (Syn.shift s) (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s))

ipra_subst corresponds [Syn.shift_subst,Syn.subst_shift]

theorem corresponds_at {F B p : PTm 2} {U s N x y z i : PTm n}
    (h : Γ ⊢[PRAAx] corresponds F B p U s N x y z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] matEq (inst2 F (inst2 p i z) x) (matMul U (inst2 B i y) s s s) s s := by
  ipra_elim h at i with [hi] using [corresponds,subst_matEq,subst_inst2,subst_matMul]

theorem sum_left {F B p q : PTm 2} {U s N x y z : PTm n}
    (perm : Γ ⊢[PRAAx] permutes p q N z) (h : Γ ⊢[PRAAx] corresponds F B p U s N x y z) :
    Γ ⊢[PRAAx] matEq (matSum F N x s) (matMul U (matSum B N y s) s s s) s s := by
  have a : Γ ⊢[PRAAx] factors B (moved p F) U (identityMat s) s s N y (pairT z x) := by
    unfold factors
    ipra_enter [hi] with [h] using [subst_corresponds,subst_matEq,subst_matMul,
      subst_identityMat,subst_inst2,subst_pairT]
    ipra_rw [moved_at _ _ _ _ _] using [subst_matEq]
    exact matEq_trans (matMul_id_right _ _ _) (matEq_symm (corresponds_at h hi))
  exact matEq_trans (sum_reindex F x s perm)
    (matEq_trans (matEq_symm ((factors_sum a N).impE (le_refl N))) (matMul_id_right _ _ _))

#print axioms sum_left

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
