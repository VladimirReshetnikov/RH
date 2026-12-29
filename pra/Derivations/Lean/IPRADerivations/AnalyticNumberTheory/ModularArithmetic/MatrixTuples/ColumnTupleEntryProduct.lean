import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleMul
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularUnit

/-! # Reading an inverse translation as a packed product test

An entry in row i and column j of the operator for g is selected
exactly when the packed product of g and j is the packed word for i. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (isEq isEq_congr isEq_ext)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m f g i j : PTm n}

theorem tupleMove_isEq (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m f))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m f)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m f)) :
    Γ ⊢[PRAAx] isEq (Tuple.move true p m f g i) j ≐ isEq (Tuple.move false p m f g j) i := by
  apply isEq_ext
  · ipra_enter [e] with [hp,hg,hi]
    ipra_rw [← e] using [Tuple.subst_move]
    exact Tuple.undo_move true hp hg hi
  · ipra_enter [e] with [hp,hg,hj]
    ipra_rw [← e] using [Tuple.subst_move]
    exact Tuple.undo_move false hp hg hj

theorem tupleWord_isEq (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] isEq i j ≐ isEq (tupleWord p m i) (tupleWord p m j) := by
  refine isEq_ext ?_ (.impI (tupleWord_injective hf.wk hi.wk hj.wk Prf.hyp0))
  ipra_enter [e]
  ipra_rw [e] using [subst_tupleWord]

theorem tupleEntry_product (hf : Γ ⊢[PRAAx] field p m)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m one))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] isEq (Tuple.move true p m one g i) j ≐
      isEq (PackedRectangle.mul p m m m (tupleWord p m g) (tupleWord p m j)) (tupleWord p m i) :=
  ipra_chain [tupleMove_isEq hf.andE₁ hg hi hj,
    ← isEq_congr (Tuple.permutation_at false p m one g j) (.eqRefl i),
    tupleWord_isEq hf (tupleMul_lt hf hg hj) hi,
    isEq_congr (tupleWord_product hf hg hj) (.eqRefl _)]

#print axioms tupleMove_isEq
#print axioms tupleWord_isEq
#print axioms tupleEntry_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
