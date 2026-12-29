import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleReduction

/-! # Reduction preserves tuple products and relative translation

A reduced packed product has a unique rank. The inverse translation
law then follows by applying forward translation and undoing it. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (changeBase_eq changeBase_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p m i j : PTm n}

theorem tupleBase_mul (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total Q m one)) :
    Γ ⊢[PRAAx] tupleBase Q p m (tupleMul Q m i j) ≐
      tupleMul p m (tupleBase Q p m i) (tupleBase Q p m j) := by
  have h := tupleReads.mul_modular hp hm (tupleBase_read hp hQ hm hd hi) (tupleBase_read hp hQ hm hd hj)
  have e := (changeBase_eq Q p m m (tupleWord_mul_modular hQ hm hi hj)).eqTrans
    (changeBase_mul _ _ _ _ _ (le_trans Common.one_le_two hp) (le_trans Common.one_le_two hQ) hd)
  exact (frameTuple_eq _ _ e).eqTrans (tupleReads.index_modular hp hm h)

theorem tupleBase_relative (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] dvd p Q)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total Q m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total Q m one)) :
    Γ ⊢[PRAAx] tupleBase Q p m (Tuple.move true Q m one i j) ≐
      Tuple.move true p m one (tupleBase Q p m i) (tupleBase Q p m j) := by
  have hk := Tuple.move_lt true hQ hi hj
  have e := (tupleBase_mul hp hQ hm hd hi hk).eqSymm
  unfold tupleMul at e
  ipra_rw [Tuple.permutation_at false p,Tuple.permutation_at false Q,Tuple.undo_move true hQ hi hj] at e
    using [subst_tupleBase]
  have r := Tuple.undo_move false hp (tupleBase_read hp hQ hm hd hi).andE₁
    (tupleBase_read hp hQ hm hd hk).andE₁
  ipra_rw [e] at r using [Tuple.subst_move]
  exact r.eqSymm

#print axioms tupleBase_mul
#print axioms tupleBase_relative

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
