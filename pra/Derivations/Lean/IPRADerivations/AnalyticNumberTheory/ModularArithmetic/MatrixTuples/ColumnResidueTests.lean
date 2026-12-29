import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnModularUnitAction
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTraceAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTargetAverage

/-! # Trace tests for the regular residue action

Any operator commuting with tuple translations also commutes with
the extended action because singular matrices act by zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 23800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle (multiplicativeAction multiplicativeRow commutingTest
  subst_size subst_mul frameTest_cases)
open RationalCyclicAction (commute_zero)
open RationalMatrixAlgebra (subst_matEq subst_matMul condVal_one condVal_zero)
open RationalProjectedEnergy (preserves subst_preserves preserves_at)
open RationalTranslatedRank (tupleAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m O : PTm n}

theorem residueProgram_multiplicative (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] multiplicativeAction residueProgram p m (Tuple.total p m one) (pairT p m) := by
  unfold multiplicativeAction multiplicativeRow
  ipra_enter [hx,hz] with [hp,hm] using [subst_size,PackedRectangle.subst_mul,subst_matEq,subst_matMul,
    subst_inst2,Tuple.subst_total,subst_pairT]
  exact (PackedRectangle.actsByUnit.atCode (residueProgram_acts hp hm hx) hz).andE₁

theorem residueProgram_commuting (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (op : let N := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args p m one))) :
    Γ ⊢[PRAAx] commutingTest residueProgram p m (Tuple.total p m one) (pairT p m) O := by
  dsimp only [commutingTest] at op ⊢
  ipra_enter [hx] with [hp,hm,op] using [subst_preserves,subst_size,subst_matEq,subst_matMul,
    subst_inst2,Tuple.subst_total,Tuple.subst_args,subst_pairT]
  ipra_scope X _ _ shifting [p,m]
  ipra_rw* [residueProgram_at] using [subst_matEq,subst_matMul]
  unfold residueAction
  ipra_cases (frameTest_cases p' m' m' X) as [bad,good] with [hp,hm,hx,op]
  · ipra_rw* [condVal_zero bad] using [subst_matEq,subst_matMul]
    exact commute_zero _ _
  ipra_rw* [condVal_one good] using [subst_matEq,subst_matMul]
  exact preserves_at op (frameTuple_read_modular hp hm hx good).andE₁

#print axioms residueProgram_multiplicative
#print axioms residueProgram_commuting

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
