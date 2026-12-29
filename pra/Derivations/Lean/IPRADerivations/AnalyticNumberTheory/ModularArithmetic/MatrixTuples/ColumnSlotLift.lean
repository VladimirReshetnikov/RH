import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCoarseAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnSlotCompression

/-! # Evaluating a marked slot from the identity operator

Lift the inverse matrix selected by the tuple. The away test
commutes with its action, so the tested identity sum can be
computed once and reused at every value of the slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
set_option maxRecDepth 27800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (basisChange basisChange_reverse signatureDepth multiplicativeAction
  commutingTest coarseLift subst_coarseLift coarseTag coarseOperator identityOperator)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {q d a h m y i U : PTm n}

def slotLift (q d a h i : PTm n) := coarseLift q d a h (tupleDual q d i)

ipra_subst slotLift [subst_coarseLift,subst_tupleDual]

theorem tupleDual.basis (hf : Γ ⊢[PRAAx] field q d) (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] basisChange q d (tupleDual q d i) (tupleWord q d i) := by
  have b := tupleDual_spec hf hi
  exact .andI b.andE₂.andE₁ (.andI b.andE₁ (basisChange_reverse hf.andE₁ b))

theorem slotOperator.translate (c : PTm n) (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] matEq (slotOperator A q d a h c m y i)
      (matMul (inst2 A (slotLift q d a h i) y) (identityOperator A q d a h c m y) m m m) m m :=
  coarseOperator.translate c hf.andE₂.andE₂ (tupleDual.basis hf hi) act

theorem slotOperator.tested (c : PTm n) (hf : Γ ⊢[PRAAx] field q d)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total q d one)) :
    Γ ⊢[PRAAx] matEq (matMul U (slotOperator A q d a h c m y i) m m m)
      (matMul (inst2 A (slotLift q d a h i) y)
        (matMul U (identityOperator A q d a h c m y) m m m) m m m) m m := by
  have b := coarseTag.lift a h hf.andE₂.andE₂ (tupleDual.basis hf hi)
  have swap := commutingTest.atIndex comm b.andE₁.andE₁
  have tr := slotOperator.translate c hf act hi
  unfold slotLift at tr ⊢
  unfold coarseLift at tr ⊢
  ipra_mat_mul [tr,swap]

#print axioms tupleDual.basis
#print axioms slotOperator.translate
#print axioms slotOperator.tested

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
