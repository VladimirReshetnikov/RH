import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularWords
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnIdentity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange

/-! # Packed inverses from one-place tuple ranks

Divide the identity rank by the given tuple. Reading the resulting
product in packed coordinates gives a right inverse, which is also a
left inverse for a square matrix over any finite residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m i : PTm n}

def tupleInv (p m i : PTm n) := Tuple.move true p m one i zero

ipra_subst tupleInv [Tuple.subst_move]

theorem tupleInv_lt (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] lt (tupleInv p m i) (Tuple.total p m one) :=
  Tuple.move_lt true hp hi (Tuple.total_pos m one hp)

theorem tupleWord_zero_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] tupleWord p m zero ≐ PackedRectangle.unit p m := by
  unfold tupleWord
  ipra_rw [Tuple.code_zero m one hp,SpreadSingular.code_identity one hp hm] using [subst_code]
  exact code_identity hp hm

theorem tupleWord_basis (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] PackedRectangle.basisChange p m (tupleWord p m i)
      (tupleWord p m (tupleInv p m i)) := by
  have e : Γ ⊢[PRAAx] tupleMul p m i (tupleInv p m i) ≐ zero :=
    (Tuple.permutation_at false p m one i (tupleInv p m i)).eqTrans
      (Tuple.undo_move true hp hi (Tuple.total_pos m one hp))
  have h := tupleWord_lt_modular hp hm (tupleInv p m i)
  refine .andI (tupleWord_lt_modular hp hm i) (.andI h (PackedRectangle.reverse_inverse hp h ?_))
  refine (tupleWord_mul_modular hp hm hi (tupleInv_lt hp hi)).eqSymm.eqTrans ?_
  ipra_rw [e] using [subst_tupleWord]
  exact tupleWord_zero_modular hp hm

theorem tupleWord_frame_modular (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p m one)) :
    Γ ⊢[PRAAx] PackedRectangle.frameTest p m m (tupleWord p m i) ≐ one := by
  have b := tupleWord_basis hp hm hi
  exact PackedRectangle.frameTest_of b.andE₂.andE₁ b.andE₂.andE₂

#print axioms tupleInv_lt
#print axioms tupleWord_zero_modular
#print axioms tupleWord_basis
#print axioms tupleWord_frame_modular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
