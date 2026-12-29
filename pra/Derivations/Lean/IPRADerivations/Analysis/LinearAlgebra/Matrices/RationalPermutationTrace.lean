import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularFrame
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedTraceColumn

/-! # Permutation traces as sums over a shifted diagonal

A matrix selecting row p(i) on the left gives the diagonal entry
A[p(i),i]. In the regular action, each copy is preserved and the
selected argument is the inverse translate of the original one.
No commutation between A and the action is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 870000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPermutationSum (boundedRange)
open RationalFiniteSum (sum)
open RationalMatrixAlgebra (cell_congr matMul subst_matMul)
open RationalMatrixTraceAndProjectors (matTrace subst_matTrace matTrace_congr_matEq matTrace_eq_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalPermutationMatrix

def shiftedDiagonal (p : PTm 2) : PTm 2 :=
  cell (fstT (var 1)) (inst2 p (var 0) (sndT (var 1))) (var 0)

theorem shiftedDiagonal_at (p : PTm 2) (i A z : PTm n) :
    Γ ⊢[PRAAx] inst2 (shiftedDiagonal p) i (pairT A z) ≐ cell A (inst2 p i z) i := by
  ipra_eval! [shiftedDiagonal,subst_cell,subst_inst2]

theorem trace_mul {p : PTm 2} {N z : PTm n} (A : PTm n) (range : Γ ⊢[PRAAx] boundedRange p N z) :
    Γ ⊢[PRAAx] matTrace (matMul (matrix p N z) A N N N) N ≐
      sum (shiftedDiagonal p) N (pairT A z) := by
  refine (matTrace_congr_matEq (mul_select A N range)).eqTrans
    (matTrace_eq_sum _ _ _ _ ?_)
  ipra_enter [hi] using [subst_selectRows]
  exact (shiftedDiagonal_at p _ _ _).eqTrans (select_at p _ _ _ hi).eqSymm

#print axioms shiftedDiagonal_at
#print axioms trace_mul

end RationalPermutationMatrix

namespace RationalProjectedEnergy.Regular

open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (permutation total total_pos args)
open RationalMatrixAverages (traceColumn traceColumn_at)
open RationalPermutationMatrix (shiftedDiagonal shiftedDiagonal_at trace_mul)
open RationalPermutationSum (copies copies_block)

theorem traceColumn_shifted {q p d f g : PTm n} (a A : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    let N := total q p d f
    Γ ⊢[PRAAx] cell (traceColumn Span.columnActions N A (a*N) (data a N (args q p d f))) g zero ≐
      sum (shiftedDiagonal (copies (permutation true))) (a*N) (pairT A (pairT N (pairT g (args q p d f)))) := by
  refine (traceColumn_at Span.columnActions A _ _ hg).eqTrans ?_
  unfold Span.columnActions
  ipra_rw [eval_action] using [subst_matTrace,subst_matMul]
  exact trace_mul A (inverse_copies a hq hp hg).andE₁

variable (a : Span n) {t : PTm n}

theorem Span.shiftedDiagonal_block (A g b : PTm n) (hq : Γ ⊢[PRAAx] le two a.q)
    (hp : Γ ⊢[PRAAx] le two a.p) (ht : Γ ⊢[PRAAx] lt t a.N) :
    Γ ⊢[PRAAx] inst2 (shiftedDiagonal (copies (permutation true))) (b*a.N + t)
      (pairT A (pairT a.N (pairT g a.args))) ≐
      cell A (b*a.N + inst2 (permutation true) t (pairT g a.args)) (b*a.N + t) :=
  (shiftedDiagonal_at _ _ _ _).eqTrans (cell_congr (.eqRefl _)
    (copies_block (permutation true) b (pairT g a.args) (total_pos a.d a.f hq hp) ht) (.eqRefl _))

#print axioms traceColumn_shifted
#print axioms Span.shiftedDiagonal_block

end RationalProjectedEnergy.Regular

end LeanProofs.IPRA.Analysis
