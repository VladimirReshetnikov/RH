import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleDisplacement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleReductionProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction

/-! # The displacement lies in the principal congruence subgroup

The representative has the same reduction as the original matrix.
Their quotient therefore reduces to the identity. Both directions
of translation by that quotient preserve every reduction class. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 21800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m a i j : PTm n}

theorem tupleBase_zero (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] tupleBase Q p m zero ≐ zero := by
  have e := (PackedRectangle.changeBase_eq Q p m m (tupleWord_zero_modular hQ hm)).eqTrans
    (PackedRectangle.changeBase_unit m hp hQ)
  exact (frameTuple_eq _ _ e).eqTrans
    (tupleReads.index_modular hp hm (.andI (Tuple.total_pos m one hp) (tupleWord_zero_modular hp hm)))

theorem tupleBase_inverse (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) :
    Γ ⊢[PRAAx] tupleBase Q p m (tupleInv Q m i) ≐ tupleInv p m (tupleBase Q p m i) := by
  refine (tupleBase_relative hp hQ hm hd hi (Tuple.total_pos m one hQ)).eqTrans ?_
  unfold tupleInv
  ipra_rw [tupleBase_zero hp hQ hm] using [Tuple.subst_move]

theorem tupleDisplacement_zero (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    Γ ⊢[PRAAx] tupleBase Q p m (tupleDisplacement Q p m i) ≐ zero := by
  have hQ := le_trans hp (le_base_pw ha)
  have hd := Common.dvd_pw p ha
  have t := tupleRepresentative_spec hp hm ha hi
  refine (tupleBase_mul hp hQ hm hd hi (tupleInv_lt hQ t.andE₁)).eqTrans ?_
  ipra_rw [tupleBase_inverse hp hQ hm hd t.andE₁,t.andE₂] using [subst_tupleMul,subst_tupleInv]
  exact tupleMul_inverse hp (tupleBase_read hp hQ hm hd hi).andE₁

theorem tupleDisplacement_fibre (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (ha : Γ ⊢[PRAAx] le one a) (hi : Γ ⊢[PRAAx] lt i (Tuple.total (pw p a) m one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total (pw p a) m one)) :
    let Q := pw p a
    let t := tupleDisplacement Q p m i
    Γ ⊢[PRAAx] (tupleBase Q p m (tupleMul Q m t j) ≐ tupleBase Q p m j) ⋏
      (tupleBase Q p m (Tuple.move true Q m one t j) ≐ tupleBase Q p m j) := by
  have hQ := le_trans hp (le_base_pw ha)
  have hd := Common.dvd_pw p ha
  have b := tupleDisplacement_lt hp hm ha hi
  have z := tupleDisplacement_zero hp hm ha hi
  have l := (tupleBase_read hp hQ hm hd hj).andE₁
  have u := tupleMul_zero_left hp hm l
  refine .andI ((tupleBase_mul hp hQ hm hd b hj).eqTrans ?_)
    ((tupleBase_relative hp hQ hm hd b hj).eqTrans ?_)
  · exact (tupleMul_eq _ _ z (.eqRefl _)).eqTrans u
  ipra_rw [z] using [Tuple.subst_move]
  exact tupleMove_of_mul hp (Tuple.total_pos m one hp) l u

#print axioms tupleBase_zero
#print axioms tupleBase_inverse
#print axioms tupleDisplacement_zero
#print axioms tupleDisplacement_fibre

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
