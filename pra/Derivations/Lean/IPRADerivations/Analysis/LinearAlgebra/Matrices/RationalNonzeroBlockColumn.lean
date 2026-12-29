import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSelector
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Selecting a nonzero block column

A nonzero rectangular matrix has a nonzero block column. Search for
the first one. Multiplication on the left preserves the equations
that fix or annihilate the original matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalNonzeroBlockColumn

open_ipra
open LeanProofs.IPRA.Foundations.BoundedReflection (wit)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm formula bounded_decidable leastAt leastAt_le leastAt_hit subst_pack)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matMul)
open RationalBlockRank (selector subst_selector col_in_field onSelectors matEq_of_selectors)
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left matMul_zero_pair_left)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (matEqB formula_matEqB)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A P E a u v h j : PTm n}

private def test : BFm 5 :=
  let b := var 2 * var 4
  matEqB (matMul (var 1) (selector (var 3) (var 4) (var 0)) b (var 3 * var 4) (var 4))
    (zeroMat b (var 4)) b (var 4)

def index (A u v h : PTm n) := leastAt (.not test) v ![A,u,v,h]

theorem subst_index {k : ℕ} (σ : Fin n → PTm k) (A u v h : PTm n) :
    Syn.subst σ (index A u v h) =
      index (Syn.subst σ A) (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ h) := by
  simp only [index,leastAt,wit,Search.mu,subst_ap2,subst_pack]
  congr 2
  funext i
  fin_cases i <;> rfl

def chosen (A u v h : PTm n) :=
  matMul A (selector v h (index A u v h)) (u*h) (v*h) h

ipra_subst chosen [subst_matMul,subst_selector,subst_index]

private theorem test_at (A u v h j : PTm n) :
    (formula test).subst (Fin.cons j ![A,u,v,h]) =
      matEq (matMul A (selector v h j) (u*h) (v*h) h) (zeroMat (u*h) h) (u*h) h := by
  simp only [test,formula_matEqB,subst_matEq,subst_matMul,subst_selector,subst_zeroMat,
    PTm.subst_mul,Syn.subst_var]
  rfl

private theorem hit_at (A u v h j : PTm n) :
    (formula (.not test)).subst (Fin.cons j ![A,u,v,h]) =
      neg (matEq (matMul A (selector v h j) (u*h) (v*h) h) (zeroMat (u*h) h) (u*h) h) := by
  rw [← test_at]
  rfl

theorem before (early : Γ ⊢[PRAAx] lt j (index A u v h)) :
    Γ ⊢[PRAAx] matEq (matMul A (selector v h j) (u*h) (v*h) h) (zeroMat (u*h) h) (u*h) h := by
  have dec := bounded_decidable (Γ := Γ) test (Fin.cons j ![A,u,v,h])
  rw [test_at] at dec
  refine .orE dec Prf.hyp0 ?_
  have hit := leastAt_le (Γ := neg (matEq (matMul A (selector v h j) (u*h) (v*h) h)
    (zeroMat (u*h) h) (u*h) h) :: Γ) (.not test) v ![A,u,v,h] (j := j)
    (by rw [hit_at]; exact Prf.hyp0)
  exact le_lt_absurd _ hit early.wk

theorem index_lt (live : Γ ⊢[PRAAx] neg (matEq A (zeroMat (u*h) (v*h)) (u*h) (v*h))) :
    Γ ⊢[PRAAx] lt (index A u v h) v := by
  ipra_rcases lt_or_le (index A u v h) v as hit | miss with [live]
  · exact hit
  refine .botE _ (live.impE (matEq_of_selectors ?_))
  ipra_enter [hj] with [miss] using
    [onSelectors,subst_matEq,subst_matMul,subst_selector,subst_index,subst_zeroMat]
  exact matEq_trans (before (lt_of_lt_of_le hj miss)) (matEq_symm (matMul_zero_left _ _ _ _))

theorem chosen_nonzero (live : Γ ⊢[PRAAx] neg (matEq A (zeroMat (u*h) (v*h)) (u*h) (v*h))) :
    Γ ⊢[PRAAx] neg (matEq (chosen A u v h) (zeroMat (u*h) h) (u*h) h) := by
  unfold chosen
  rw [← hit_at]
  exact leastAt_hit (.not test) v ![A,u,v,h] (index_lt live)

theorem chosen_block (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E a u v h A)
    (live : Γ ⊢[PRAAx] neg (matEq A (zeroMat (u*h) (v*h)) (u*h) (v*h))) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u one h (chosen A u v h) := by
  have e := isBlockAlgMat_matMul alg ha (col_in_field alg (index_lt live))
  ipra_rw [one_mul h] at e using [subst_isBlockAlgMat,subst_matMul]
  exact e

theorem chosen_fixed (fix : Γ ⊢[PRAAx] matEq (matMul P A (u*h) (u*h) (v*h)) A (u*h) (v*h)) :
    Γ ⊢[PRAAx] matEq (matMul P (chosen A u v h) (u*h) (u*h) h) (chosen A u v h) (u*h) h :=
  matMul_replace_left _ h fix

theorem chosen_killed (kill : Γ ⊢[PRAAx] matEq (matMul P A (u*h) (u*h) (v*h))
    (zeroMat (u*h) (v*h)) (u*h) (v*h)) :
    Γ ⊢[PRAAx] matEq (matMul P (chosen A u v h) (u*h) (u*h) h) (zeroMat (u*h) h) (u*h) h :=
  matMul_zero_pair_left _ h kill

#print axioms before
#print axioms index_lt
#print axioms chosen_nonzero
#print axioms chosen_block
#print axioms chosen_fixed
#print axioms chosen_killed

end LeanProofs.IPRA.Analysis.RationalNonzeroBlockColumn
