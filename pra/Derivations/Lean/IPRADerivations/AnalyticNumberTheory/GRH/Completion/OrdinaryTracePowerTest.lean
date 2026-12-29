import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryTraceSplitPrime
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameFieldPowerPresentation

/-! # The local power test on the ordinary trace order

Fix a regular block representative K on a split quotient of A.
The level supplies the field, the auxiliary prime and the row at
the precision dictated by the proposed factor. Only integrality of
the evaluation and the residue path are tested at that row. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open ModularArithmetic.PackedRectangle (presentationPrecision pathReduction
  quotient_no_fieldPowerPresentation)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalCharacteristicVariation (fieldPowerPresentation)
open RationalMatrixAlgebra (matMul matEq identityMat integralRect)
open RationalSplitColumn (unitBasisEigenrow rationalEvaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b m i A K X Y : PTm n}

theorem level_power_test (z F C d e : PTm n) (steps : PTm 2) (x k B D R : PTm n)
    (hb : Γ ⊢[PRAAx] prime b) (hm : Γ ⊢[PRAAx] le two m) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a b b T.dim A)
    (mem : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a m m T.dim K)
    (hx : let T := levelTables z
      Γ ⊢[PRAAx] isBlockAlgMat T.E T.a m b T.dim X)
    (act : let h := (levelTables z).dim
      Γ ⊢[PRAAx] matEq (matMul K X (m*h) (m*h) (b*h))
        (matMul X A (m*h) (b*h) (b*h)) (m*h) (b*h))
    (sec : let h := (levelTables z).dim
      Γ ⊢[PRAAx] matEq (matMul X Y (m*h) (b*h) (m*h)) (identityMat (m*h)) (m*h) (m*h)) :
    let T := levelTables z
    let p := splitPrime z F
    let a := presentationPrecision p K C m b T.dim
    ∃ L, Γ ⊢[PRAAx] prime p ⋏ lt F p ⋏ unitBasisEigenrow p a T.E T.a T.dim L ⋏
      ((integralRect p (rationalEvaluation m T.dim T.a L K) m m ⋏
        pathReduction steps p m i x k B D R (rationalEvaluation m T.dim T.a L K)) ⟶
        neg (fieldPowerPresentation T.E T.a A b T.dim C d e)) := by
  intro T p a
  obtain ⟨L,h⟩ := split_at_level (Γ := Γ) z F a
  ipra_obtain ⟨hp,big,row⟩ := h
  have field := tables_field (Γ := Γ) (binaryIndex z) (ternaryIndex z)
  have hh := (marked_tables (Γ := Γ) (binaryIndex z) (ternaryIndex z)).andE₁.andE₁
  refine ⟨L,.andI hp (.andI big (.andI row ?_))⟩
  ipra_enter [loc] with [field,hh,hb,ha,mem,hx,act,sec,hp,hm,hi,row]
  exact quotient_no_fieldPowerPresentation d e field hh hb ha mem hx act sec hp hm hi row
    loc.andE₁ loc.andE₂

#print axioms level_power_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryTraceOrder
