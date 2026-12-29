import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueAction

/-! # Entries of the regular action on packed residues

A singular matrix gives the zero entry everywhere. Otherwise row i
has a single one at the column obtained by inverse translation of i. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 19800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field valid_of_belongs)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (frameTest frameTest_cases subst_frameTest)
open GaussianPolynomialDeterminantTerms (cell)
open RationalBlockTriangular (zeroMat_at)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra (cell_congr condVal condVal_zero condVal_one subst_condVal isEq subst_isEq
  identityMat_at)
open RationalTranslatedRank (tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m g i j : PTm n}

def residueDelta (p m X i j : PTm n) :=
  condVal (frameTest p m m X)
    (condVal (isEq (Tuple.move true p m one (frameTuple p m X) i) j) scalarOne scalarZero) scalarZero

ipra_subst residueDelta [subst_condVal,subst_frameTest,subst_isEq,Tuple.subst_move,subst_frameTuple,
  subst_scalarOne,subst_scalarZero]

theorem tupleOperator_at (hp : Γ ⊢[PRAAx] le two p) (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m one))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (tupleOperator p m g) i j ≐
      condVal (isEq (Tuple.move true p m one g i) j) scalarOne scalarZero := by
  unfold tupleOperator
  exact ipra_chain [cell_congr (tuple_action_at _ _ _) (.eqRefl _) (.eqRefl _),
    RationalPermutationMatrix.matrix_at _ _ hi hj,
    cell_congr (.eqRefl _) (Tuple.permutation_at true _ _ _ _ _) (.eqRefl _),
    identityMat_at _ _ _ (Tuple.move_lt true hp hg hi) hj]

theorem residueAction_at (X : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (residueAction p m X) i j ≐ residueDelta p m X i j := by
  unfold residueAction residueDelta
  ipra_cases (frameTest_cases p m m X) as [bad,good] with [hf,hi,hj]
  · exact ipra_chain [cell_congr (condVal_zero bad) (.eqRefl _) (.eqRefl _),
      zeroMat_at _ _ _ _ hi hj, ← condVal_zero bad]
  have v := valid_of_belongs hf.andE₁ hf.andE₂.andE₁
    (matrix_belongs hf (independent_of_frame hf.andE₁ (le_refl _) good))
  exact ipra_chain [cell_congr (condVal_one good) (.eqRefl _) (.eqRefl _),
    tupleOperator_at hf.andE₁ (Tuple.index_lt hf.andE₁ v) hi hj, ← condVal_one good]

theorem residueDelta_tupleWord (i j : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m one)) :
    Γ ⊢[PRAAx] residueDelta p m (tupleWord p m g) i j ≐
      condVal (isEq (Tuple.move true p m one g i) j) scalarOne scalarZero := by
  unfold residueDelta
  refine (condVal_one (tupleWord_frame hf hg)).eqTrans ?_
  ipra_rw [frameTuple_tupleWord hf hg] using [subst_condVal,subst_isEq,Tuple.subst_move]

theorem residueAction_tupleWord_at (hf : Γ ⊢[PRAAx] field p m)
    (hg : Γ ⊢[PRAAx] lt g (Tuple.total p m one))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] cell (residueAction p m (tupleWord p m g)) i j ≐
      condVal (isEq (Tuple.move true p m one g i) j) scalarOne scalarZero :=
  (residueAction_at _ hf hi hj).eqTrans (residueDelta_tupleWord i j hf hg)

#print axioms tupleOperator_at
#print axioms residueAction_at
#print axioms residueDelta_tupleWord
#print axioms residueAction_tupleWord_at

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
