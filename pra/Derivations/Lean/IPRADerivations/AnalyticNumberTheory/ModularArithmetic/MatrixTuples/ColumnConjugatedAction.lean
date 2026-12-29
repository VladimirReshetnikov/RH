import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnResidueAction

/-! # Factoring the action of a conjugated family

For a fixed change of basis, the two outside operators are independent
of the middle tuple. Singularity of the initial matrix is harmless,
since its operator and all translated operators then vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 18800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open PackedRectangle (size mul conjugate basisChange blockShear)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m b X K L Y i : PTm n}

theorem residueAction_conjugate (hf : Γ ⊢[PRAAx] field p m)
    (hx : Γ ⊢[PRAAx] lt X (size p m m))
    (b : Γ ⊢[PRAAx] basisChange p m K L) (hi : Γ ⊢[PRAAx] tupleReads p m i Y) :
    let N := Tuple.total p m one
    let U := tupleOperator p m (frameTuple p m K)
    let V := tupleOperator p m (frameTuple p m L)
    let A := matMul (residueAction p m X) U N N N
    Γ ⊢[PRAAx] matEq (residueAction p m (mul p m m m X (conjugate p m K L Y)))
      (matMul (matMul A (tupleOperator p m i) N N N) V N N N) N N := by
  ipra_obtain ⟨k,l⟩ := basisTuple_read hf b
  have u := tupleReads.mul hf k hi
  have v := tupleReads.mul hf u l
  refine matEq_trans (residueAction_right hf hx v) ?_
  have f := tupleOperator_mul hf k.andE₁ hi.andE₁
  have g := tupleOperator_mul hf u.andE₁ l.andE₁
  ipra_mat_mul [g,f]

theorem residueAction_shear (R : PTm n) (hf : Γ ⊢[PRAAx] field p m)
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (hb : Γ ⊢[PRAAx] le b m)
    (g : Γ ⊢[PRAAx] basisChange p m K L) :
    let N := Tuple.total p m one
    let U := tupleOperator p m (frameTuple p m K)
    let V := tupleOperator p m (frameTuple p m L)
    let A := matMul (residueAction p m X) U N N N
    let S := conjugate p m K L (blockShear p m b (monus m b) R)
    Γ ⊢[PRAAx] matEq (residueAction p m (mul p m m m X S))
      (matMul (matMul A (tupleOperator p m (radicalTuple p m b R)) N N N) V N N N) N N :=
  residueAction_conjugate hf hx g (tupleReads.radical R hf hb)

#print axioms residueAction_conjugate
#print axioms residueAction_shear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
