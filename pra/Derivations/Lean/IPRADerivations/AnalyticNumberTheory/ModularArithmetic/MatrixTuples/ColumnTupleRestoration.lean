import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits

/-! # Cancelling right factors on tuple ranks

The rank of the inverse is obtained by inverse translation of
the identity. Right cancellation recovers an arbitrary rank from
its displacement relative to a chosen representative. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (mul_eq mul_restore)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i j : PTm n}

theorem tupleMul_inverse (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] tupleMul p m i (tupleInv p m i) ≐ zero :=
  (Tuple.permutation_at false p m one i _).eqTrans
    (Tuple.undo_move true hp hi (Tuple.total_pos m one hp))

theorem tupleMul_restore (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one)) :
    Γ ⊢[PRAAx] tupleMul p m (tupleMul p m i (tupleInv p m j)) j ≐ i := by
  have t := tupleMul_lt_modular hp hi (tupleInv_lt hp hj)
  have e := (tupleWord_mul_modular hp hm t hj).eqTrans
    ((mul_eq _ _ _ _ (tupleWord_mul_modular hp hm hi (tupleInv_lt hp hj)) (.eqRefl _)).eqTrans
      (mul_restore hp (tupleWord_basis hp hm hj).andE₂.andE₂ (tupleWord_lt_modular hp hm i)))
  exact (tupleReads.index_modular hp hm (.andI (tupleMul_lt_modular hp t hj) e)).eqSymm.eqTrans
    (frameTuple_tupleWord_modular hp hm hi)

theorem tupleMove_of_mul {k : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) (hj : Γ ⊢[PRAAx] lt j (Tuple.total p m one))
    (e : Γ ⊢[PRAAx] tupleMul p m i j ≐ k) :
    Γ ⊢[PRAAx] Tuple.move true p m one i k ≐ j := by
  have u := (Tuple.permutation_at false p m one i j).eqSymm.eqTrans e
  ipra_rw [u.eqSymm] using [Tuple.subst_move]
  exact Tuple.undo_move false hp hi hj

#print axioms tupleMul_inverse
#print axioms tupleMul_restore
#print axioms tupleMove_of_mul

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
