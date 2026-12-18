import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGeneratedSpan
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLocalTests
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationEntries
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRankZeroProduct

/-! # Test the local lattice on the original generating matrix

Undo the exchange of the row coordinates with an integral permutation.
The local row basis then reads the result by an integral linear map.
This argument does not require integrality of the selected coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (controlledBy controlled_of_factor)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (rank_dimensions)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalDivision (reciprocal subst_reciprocal)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisCoord_integral)
open RationalMatrixAlgebra
open RationalPermutationMatrix (matrix matrix_unimodular shuffle subst_matrix subst_shuffle)
open RationalPermutationSum (interleave_permutes separate)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p R V W l m N s : PTm n}

namespace RationalPermutationMatrix

theorem undo_shuffle (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] le one N)
    (hm : Γ ⊢[PRAAx] le one m) :
    let D := matrix separate (N*m) (pairT N m)
    Γ ⊢[PRAAx] integralRect p D (m*N) (N*m) ⋏
      matEq (matMul D (shuffle N m) (m*N) (N*m) (m*N)) (identityMat (m*N)) (m*N) (m*N) := by
  intro D
  ipra_rw [mul_comm m N] using [subst_integralRect,subst_matEq,subst_matMul,subst_identityMat]
  have u := matrix_unimodular hp (interleave_permutes hn hm)
  exact .andI u.andE₂.andE₁ u.andE₂.andE₂.andE₂

theorem control_shuffled (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one m) (hl : Γ ⊢[PRAAx] le l (m*N))
    (read : Γ ⊢[PRAAx] matEq (matMul (shuffle N m) (matMul R V (m*N) l s)
      (N*m) (m*N) s) W (N*m) s) :
    Γ ⊢[PRAAx] controlledBy p (rowBasis p R (m*N) l) V l (identityMat (N*m)) W (N*m) s := by
  let D := matrix separate (N*m) (pairT N m)
  let B := rowBasisCoord p R (m*N) l
  let Y := matMul R V (m*N) l s
  have undo := undo_shuffle hp hn hm
  have back : Γ ⊢[PRAAx] matEq (matMul D (matMul (identityMat (N*m)) W (N*m) (N*m) s)
      (m*N) (N*m) s) Y (m*N) s := by
    refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_trans (matMul_id_left _ _ _) (matEq_symm read))) ?_
    exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans (matMul_congr_left _ _ _ _ undo.andE₂) (matMul_id_left _ _ _))
  have hb := rowBasisCoord_integral p R (m*N) l hp hl
  refine controlled_of_factor hp (integralRect_matMul _ _ _ _ _ _ hp hb undo.andE₁) ?_
  exact matEq_trans (matMul_assoc B R V l (m*N) l s)
    (matEq_trans (matMul_congr_right B l (m*N) s (matEq_symm back))
      (matEq_symm (matMul_assoc _ _ _ _ _ _ _)))

theorem control_at_primes (b Z X : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hm : Γ ⊢[PRAAx] le one m) (hl : Γ ⊢[PRAAx] le l (m*N))
    (read : Γ ⊢[PRAAx] matEq (matMul (shuffle N m)
      (matMul R (scaleMat (reciprocal b) Z l s) (m*N) l s) (N*m) (m*N) s)
      (scaleMat (reciprocal b) X (N*m) s) (N*m) s) :
    let p := var 0
    let row := rowBasis p (Syn.shift R) (Syn.shift (m*N)) (Syn.shift l)
    let a := reciprocal (Syn.shift b)
    let V := scaleMat a (Syn.shift Z) (Syn.shift l) (Syn.shift s)
    let W := scaleMat a (Syn.shift X) (Syn.shift (N*m)) (Syn.shift s)
    Γ ⊢[PRAAx] Fm.all (prime p ⟶ controlledBy p row V (Syn.shift l) (identityMat (Syn.shift (N*m)))
      W (Syn.shift (N*m)) (Syn.shift s)) := by
  dsimp only
  ipra_enter [hp] with [hn,hm,hl,read] using [subst_matEq,subst_matMul,subst_scaleMat,subst_shuffle,
    subst_reciprocal,subst_identityMat,RationalCyclicAction.subst_controlledBy,RationalLocalLattice.subst_rowBasis]
  exact control_shuffled hp hn hm hl read

#print axioms control_at_primes
#print axioms undo_shuffle
#print axioms control_shuffled

end RationalPermutationMatrix

namespace RationalProjectedEnergy.Regular.Span

theorem generated_control (a : Span n) (X c k : PTm n)
    (hq : Γ ⊢[PRAAx] le two a.q) (hp : Γ ⊢[PRAAx] le two a.p)
    (hm : Γ ⊢[PRAAx] le one m) (prime_p : Γ ⊢[PRAAx] prime p) :
    let e := a.generated X m k
    let V := scaleMat c e.originalColumns e.target k
    Γ ⊢[PRAAx] controlledBy p (e.readoutAt p).F V e.target (identityMat (e.N*m))
      (scaleMat c X (e.N*m) k) (e.N*m) k := by
  intro e V
  have hl := (rank_dimensions e.table e.cols (sym (Γ := Γ) e.rows) (pivots e.rows)).andE₁
  exact RationalPermutationMatrix.control_shuffled prime_p (a.laws hq hp).andE₁ hm hl
    (a.recover_scaled X c k hq hp hm)

#print axioms generated_control

end RationalProjectedEnergy.Regular.Span

end LeanProofs.IPRA.Analysis
