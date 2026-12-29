import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameFactor

/-! # The regular representation extended by zero over a residue ring

The tuple ranks index only invertible matrices. A singular input
acts as zero. Since both factors of an invertible product are
invertible, this extension preserves every packed product. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open PackedRectangle (size frameTest frameTest_cases frameTest_factor frameTest_singular_right
  subst_frameTest)
open RationalBlockTriangular (matMul_zero_left matMul_zero_right)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalTranslatedRank (tuple_action)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j X Y : PTm n}

theorem tupleReads.acts_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] tupleReads p m i X) :
    Γ ⊢[PRAAx] residueAction p m X ≐ tupleOperator p m i := by
  have test := tupleWord_frame_modular hp hm h.andE₁
  ipra_rw [h.andE₂] at test using [subst_frameTest]
  refine (condVal_one test).eqTrans ?_
  ipra_rw [tupleReads.index_modular hp hm h] using [subst_tupleOperator]

theorem tupleOperator_mul_modular (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (tupleOperator p m (tupleMul p m i j))
      (matMul (tupleOperator p m i) (tupleOperator p m j) N N N) N N :=
  action_mul (tuple_action m one hp) hi hj

private theorem singular_left (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hy : Γ ⊢[PRAAx] frameTest p m m Y ≐ zero) :
    Γ ⊢[PRAAx] frameTest p m m (PackedRectangle.mul p m m m X Y) ≐ zero := by
  ipra_cases (frameTest_cases p m m (PackedRectangle.mul p m m m X Y)) as [bad,good] with [hp,hy]
  · exact bad
  have e := frameTest_factor (le_trans Common.one_le_two hp) good
    (.eqRefl (PackedRectangle.mul p m m m X Y))
  exact one_ne_zero _ (e.eqSymm.eqTrans hy)

theorem residueAction_mul (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (hy : Γ ⊢[PRAAx] lt Y (size p m m)) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] matEq (residueAction p m (PackedRectangle.mul p m m m X Y))
      (matMul (residueAction p m X) (residueAction p m Y) N N N) N N := by
  ipra_cases (frameTest_cases p m m X) as [bad,x] with [hp,hm,hx,hy]
  · unfold residueAction
    ipra_rw [condVal_zero (frameTest_singular_right Y hp bad),condVal_zero bad]
      using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_zero_left _ _ _ _)
  ipra_cases (frameTest_cases p m m Y) as [bad,y] with [hp,hm,hx,hy,x]
  · unfold residueAction
    ipra_rw [condVal_zero (singular_left X hp bad),condVal_zero bad] using [subst_matEq,subst_matMul]
    exact matEq_symm (matMul_zero_right _ _ _ _)
  have a := frameTuple_read_modular hp hm hx x
  have b := frameTuple_read_modular hp hm hy y
  have c := tupleReads.mul_modular hp hm a b
  ipra_rw [tupleReads.acts_modular hp hm c,tupleReads.acts_modular hp hm a,
    tupleReads.acts_modular hp hm b] using [subst_matEq,subst_matMul]
  exact tupleOperator_mul_modular hp a.andE₁ b.andE₁

#print axioms tupleReads.acts_modular
#print axioms tupleOperator_mul_modular
#print axioms residueAction_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
