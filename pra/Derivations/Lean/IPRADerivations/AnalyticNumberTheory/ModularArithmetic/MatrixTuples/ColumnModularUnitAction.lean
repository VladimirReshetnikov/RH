import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularOperators
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitTrace

/-! # A packed action for the trace comparison

Rank zero reads the identity, so the regular representation extended
by zero is unital. Every in-range multiplier satisfies both product
laws required for a change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle (size subst_size actsByUnit basisChange)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (inverse_at)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalPermutationMatrix (subst_matrix)
open RationalTranslatedRank (tuple_action_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i G H : PTm n}

theorem tupleMul_zero_left (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] tupleMul p m zero i ≐ i := by
  have hz : Γ ⊢[PRAAx] lt zero (Tuple.total p m one) := Tuple.total_pos m one hp
  have e := tupleWord_mul_modular hp hm hz hi
  ipra_rw [tupleWord_zero_modular hp hm,PackedRectangle.unit_mul hp (tupleWord_lt_modular hp hm i)]
    at e using [PackedRectangle.subst_mul]
  exact (tupleReads.index_modular hp hm (.andI (tupleMul_lt_modular hp hz hi) e)).eqSymm.eqTrans
    (frameTuple_tupleWord_modular hp hm hi)

theorem tupleOperator_zero (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (tupleOperator p m zero) (identityMat N) N N := by
  intro N
  refine matEq_trans (matEq_of_eq (tuple_action_at _ _ _)) ?_
  unfold matEq matEqRow N
  ipra_enter [hi,hj] with [hp,hm] using [Tuple.subst_total,Tuple.subst_args,
    subst_matrix,subst_rationalEq,subst_cell,subst_identityMat]
  have e := (Tuple.permutes_ranks hp (le_trans (Common.one_le_succ _) hi)).andE₂.andE₂.andE₁
  exact rationalEq_of_eq ((RationalPermutationMatrix.matrix_at _ _ hi hj).eqTrans (cell_congr (.eqRefl _)
    ((congrInst2 _ (tupleMul_zero_left hp hm hi).eqSymm (.eqRefl _)).eqTrans
      (inverse_at _ _ _ _ _ e hi)) (.eqRefl _)))

theorem residueAction_unit (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (residueAction p m (PackedRectangle.unit p m)) (identityMat N) N N := by
  have h : Γ ⊢[PRAAx] tupleReads p m zero (PackedRectangle.unit p m) :=
    .andI (Tuple.total_pos m one hp) (tupleWord_zero_modular hp hm)
  exact matEq_trans (matEq_of_eq (tupleReads.acts_modular hp hm h)) (tupleOperator_zero hp hm)

def residueProgram : PTm 2 := residueAction (fstT (var 1)) (sndT (var 1)) (var 0)

theorem residueProgram_at (p m X : PTm n) :
    Γ ⊢[PRAAx] inst2 residueProgram X (pairT p m) ≐ residueAction p m X := by
  ipra_eval [residueProgram,subst_residueAction]

theorem residueProgram_acts (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hg : Γ ⊢[PRAAx] lt G (size p m m)) :
    Γ ⊢[PRAAx] actsByUnit residueProgram p m G (Tuple.total p m one) (pairT p m) := by
  refine .andI ?_ ?_
  · ipra_rw [residueProgram_at] using [subst_matEq]
    exact residueAction_unit hp hm
  ipra_enter [hj] with [hp,hm,hg] using [subst_size,Tuple.subst_total,subst_pairT]
  ipra_rw* [residueProgram_at] using [subst_matEq,subst_matMul]
  exact .andI (residueAction_mul hp hm hg hj) (residueAction_mul hp hm hj hg)

theorem residueProgram_actsByUnit (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (b : Γ ⊢[PRAAx] basisChange p m G H) :
    Γ ⊢[PRAAx] actsByUnit residueProgram p m G (Tuple.total p m one) (pairT p m) :=
  residueProgram_acts hp hm b.andE₁

#print axioms tupleMul_zero_left
#print axioms tupleOperator_zero
#print axioms residueAction_unit
#print axioms residueProgram_at
#print axioms residueProgram_acts
#print axioms residueProgram_actsByUnit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
