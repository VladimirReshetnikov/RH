import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleRestoration
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResiduePoint
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOrbitMinimum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry

/-! # The dual tuple acts by the transposed permutation

Use the product with the inverse rank and the isometry of the
permutation. Both statements hold for arbitrary moduli at least
two. No field assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (basisChange)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalMatrixAlgebra
open RationalPermutationMatrix (transpose_mul)
open RationalTranslatedRank (tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i : PTm n}

theorem tupleOperator_orthogonal (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let N := Tuple.total p m one
    let T := tupleOperator p m i
    Γ ⊢[PRAAx] matEq (matMul (transpose T N N) T N N N) (identityMat N) N N := by
  dsimp only [tupleOperator]
  ipra_rw* [tuple_action_at] using [subst_matEq,subst_matMul,subst_transpose]
  have t := Tuple.permutes_ranks hp hi
  exact transpose_mul (q := Tuple.permutation false) (.andI t.andE₂.andE₁
    (.andI t.andE₁ (.andI t.andE₂.andE₂.andE₂ t.andE₂.andE₂.andE₁)))

theorem tupleOperator_inverse (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (tupleOperator p m (tupleInv p m i)) (transpose (tupleOperator p m i) N N) N N := by
  intro N
  have e := tupleOperator_mul_modular hp hi (tupleInv_lt hp hi)
  dsimp only at e
  ipra_rw [tupleMul_inverse hp hi] at e using [subst_matEq,subst_tupleOperator]
  have inv := matEq_trans (matEq_symm e) (tupleOperator_zero hp hm)
  have orth := tupleOperator_orthogonal hp hi
  exact matEq_trans (matEq_symm (matMul_inverse_pair_left _ N orth))
    (matEq_trans (matMul_congr_right _ _ _ _ inv) (matMul_id_right _ _ _))

theorem residueAction_dual (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (residueAction p m (tupleDual p m i)) (transpose (tupleOperator p m i) N N) N N := by
  have eq := basisChange.frameInverse_eq hp (tupleWord_basis hp hm hi)
  have read : Γ ⊢[PRAAx] tupleReads p m (tupleInv p m i) (tupleDual p m i) :=
    .andI (tupleInv_lt hp hi) eq.eqSymm
  exact matEq_trans (matEq_of_eq (tupleReads.acts_modular hp hm read)) (tupleOperator_inverse hp hm hi)

#print axioms tupleOperator_orthogonal
#print axioms tupleOperator_inverse
#print axioms residueAction_dual

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
