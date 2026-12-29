import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTupleFibreCommutant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralCharacter

/-! # Central trace weights of fine tuple operators

Use one operator commuting with translations at the fine level.
The tests on packed units form a class function. For a table of
translates this holds for arbitrary coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle (size subst_size frameTest subst_frameTest centralUnits centralUnitRow)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalMatrixAverages (subst_test)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq matTrace_mul_cyclic trace_mul_cyclic_of_commute)
open RationalProjectedEnergy (preserves preserves_at subst_preserves)
open RationalTranslatedRank (tupleAction tupleTable tuple_preserves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m O X Y i : PTm n}

def weightData (p m O : PTm n) := pairT (pairT p m) O

def tupleWeight : PTm 2 :=
  let p := fstT (fstT (var 1))
  let m := sndT (fstT (var 1))
  RationalMatrixAverages.test (residueAction p m (var 0)) (sndT (var 1)) (Tuple.total p m one)

ipra_subst weightData [subst_pairT]

theorem tupleWeight_at (p m O X : PTm n) :
    Γ ⊢[PRAAx] inst2 tupleWeight X (weightData p m O) ≐
      RationalMatrixAverages.test (residueAction p m X) O (Tuple.total p m one) := by
  ipra_eval! [tupleWeight,weightData,subst_test,subst_residueAction,Tuple.subst_total]

theorem tupleWeight_read (O : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] tupleReads p m i X) :
    Γ ⊢[PRAAx] inst2 tupleWeight X (weightData p m O) ≐
      RationalMatrixAverages.test (tupleOperator p m i) O (Tuple.total p m one) := by
  ipra_rw [tupleWeight_at,tupleReads.acts_modular hp hm h] using [subst_test]

theorem tupleWeight_swap (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (op : let N := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args p m one)))
    (hx : Γ ⊢[PRAAx] lt X (size p m m)) (ux : Γ ⊢[PRAAx] frameTest p m m X ≐ one)
    (hy : Γ ⊢[PRAAx] lt Y (size p m m)) :
    Γ ⊢[PRAAx] inst2 tupleWeight (PackedRectangle.mul p m m m X Y) (weightData p m O) ≐
      inst2 tupleWeight (PackedRectangle.mul p m m m Y X) (weightData p m O) := by
  have r := frameTuple_read_modular hp hm hx ux
  have c := preserves_at op r.andE₁
  change Γ ⊢[PRAAx] matEq (matMul O (tupleOperator p m (frameTuple p m X)) _ _ _)
    (matMul (tupleOperator p m (frameTuple p m X)) O _ _ _) _ _ at c
  ipra_rw [(tupleReads.acts_modular hp hm r).eqSymm] at c using [subst_matEq,subst_matMul]
  ipra_rw* [tupleWeight_at] using [subst_test]
  unfold RationalMatrixAverages.test
  let N := Tuple.total p m one
  exact ipra_chain [matTrace_congr_matEq (matMul_congr_left O N N N (residueAction_mul hp hm hx hy)),
    matTrace_mul_cyclic _ O N N,trace_mul_cyclic_of_commute (residueAction p m Y) c,
    matTrace_mul_cyclic O _ N N,
    ← matTrace_congr_matEq (matMul_congr_left O N N N (residueAction_mul hp hm hy hx))]

theorem tupleWeight_central (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m)
    (op : let N := Tuple.total p m one
      Γ ⊢[PRAAx] preserves tupleAction O N N (pairT N (Tuple.args p m one))) :
    Γ ⊢[PRAAx] centralUnits tupleWeight p m (weightData p m O) := by
  unfold centralUnits centralUnitRow
  ipra_enter [hx,ux,hy,_uy] with [hp,hm,op] using [subst_size,subst_frameTest,subst_preserves,
    subst_pairT,Tuple.subst_total,Tuple.subst_args,subst_rationalEq,subst_inst2,
    PackedRectangle.subst_mul,subst_weightData]
  exact rationalEq_of_eq (tupleWeight_swap hp hm op hx ux hy)

theorem tableWeight_central (c : PTm 2) (x : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] centralUnits tupleWeight p m (weightData p m (tupleTable c p m one x)) :=
  tupleWeight_central hp hm (tuple_preserves c m one x hp)

#print axioms tupleWeight_at
#print axioms tupleWeight_read
#print axioms tupleWeight_swap
#print axioms tupleWeight_central
#print axioms tableWeight_central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
