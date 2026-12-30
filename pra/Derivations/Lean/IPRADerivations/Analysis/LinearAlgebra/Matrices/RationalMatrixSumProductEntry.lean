import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
import IPRADerivations.Core.InductTactics

/-! # Reading an entry after applying a sum of square matrices

The right factor can have any number of columns. Both product entries
and finite sums are normalized, so the summands may use arbitrary
representatives of the corresponding rational values. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (matAdd_at matMul_zero_left zeroMat_at)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_add_congr
  recode_eq_of_rationalEq)
open RationalFiniteSum (sum sum_well_formed subst_sum)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left)
open RationalNormalForm (normalize_fixed_point)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {N y m X k i j : PTm n}

theorem matSum_mul_cell_eq_sum_of_rationalEq (f : PTm 2) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rationalEq (inst2 f (var 0) (Syn.shift x))
        (cell (matMul (inst2 F (var 0) (Syn.shift y)) (Syn.shift X)
          (Syn.shift m) (Syn.shift m) (Syn.shift k)) (Syn.shift i) (Syn.shift j)))) :
    Γ ⊢[PRAAx] cell (matMul (matSum F N y m) X m m k) i j ≐ sum f N x := by
  have h : Γ ⊢[PRAAx] rationalEq (cell (matMul (matSum F N y m) X m m k) i j) (sum f N x) := by
    ipra_induct_upto N (trivial) using [subst_rationalEq,subst_cell,subst_matMul,subst_matSum,subst_sum]
    · exact ipra_chain rationalEq_trans [
        matEq_at (matMul_congr_left X m m k (matSum_zero F y m)) hi hj,
        matEq_at (matMul_zero_left m m k X) hi hj,
        rationalEq_of_eq ((zeroMat_at _ _ _ _ hi hj).eqTrans (rational_sum_zero f x).eqSymm)]
    · ipra_step [ih,ht] with [hi,hj] using
        [subst_rationalEq,subst_cell,subst_matMul,subst_matSum,subst_sum]
      exact ipra_chain rationalEq_trans [
        matEq_at (matMul_congr_left _ _ _ _ (matSum_succ F _ _ _)) hi hj,
        matEq_at (matMul_add_left _ _ _ _ _ _) hi hj,
        rationalEq_of_eq (matAdd_at _ _ _ _ _ _ hi hj),
        rationalEq_add_congr ih (rationalEq_symm (terms.allOpen.wk2.impE ht)),
        rationalEq_of_eq (RationalFiniteSum.sum_succ f _ _).eqSymm]
  exact ipra_chain [
    ← normalize_fixed_point _ (wellFormedRect_at (wellFormedRect_matMul _ _ _ _ _) hi hj),
    recode_eq_of_rationalEq h, normalize_fixed_point _ (sum_well_formed f N x)]

theorem matSum_mul_cell_eq_sum (f : PTm 2) (x : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ cell (matMul (inst2 F (var 0) (Syn.shift y)) (Syn.shift X)
        (Syn.shift m) (Syn.shift m) (Syn.shift k)) (Syn.shift i) (Syn.shift j))) :
    Γ ⊢[PRAAx] cell (matMul (matSum F N y m) X m m k) i j ≐ sum f N x := by
  apply matSum_mul_cell_eq_sum_of_rationalEq f x hi hj
  ipra_enter [ht]
  exact rationalEq_of_eq (terms.allOpen.wk.impE ht)

#print axioms matSum_mul_cell_eq_sum_of_rationalEq
#print axioms matSum_mul_cell_eq_sum

end LeanProofs.IPRA.Analysis.RationalGreedySubspaceSelection
