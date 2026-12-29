import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitClass
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwinedTraceSums

/-! # Central trace tables of multiplicative matrix actions

Commuting the test through the first factor and cycling the trace
interchanges any two bounded inputs. No invertibility is needed
for this identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_congr)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul matMul_congr_right)
open RationalMatrixAverages (test subst_test test_products_intertwine)
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {q m d y F X Z : PTm n}

def multiplicativeRow (A : PTm 2) (q m d y X : PTm n) :=
  let Q := Syn.shift q
  let M := Syn.shift m
  let D := Syn.shift d
  let act := fun i => inst2 A i (Syn.shift y)
  Fm.all (lt (var 0) (size Q M M) ⟶
    matEq (act (mul Q M M M (Syn.shift X) (var 0)))
      (matMul (act (Syn.shift X)) (act (var 0)) D D D) D D)

def multiplicativeAction (A : PTm 2) (q m d y : PTm n) :=
  Fm.all (lt (var 0) (size (Syn.shift q) (Syn.shift m) (Syn.shift m)) ⟶
    multiplicativeRow A (Syn.shift q) (Syn.shift m) (Syn.shift d) (Syn.shift y) (var 0))

def commutingTest (A : PTm 2) (q m d y F : PTm n) :=
  let D := Syn.shift d
  let op := inst2 A (var 0) (Syn.shift y)
  Fm.all (lt (var 0) (size (Syn.shift q) (Syn.shift m) (Syn.shift m)) ⟶
    matEq (matMul (Syn.shift F) op D D D) (matMul op (Syn.shift F) D D D) D D)

ipra_subst multiplicativeRow [Syn.shift_subst,Syn.subst_shift,subst_size,subst_matEq,
  subst_inst2,subst_mul,subst_matMul]
ipra_subst multiplicativeAction [Syn.shift_subst,Syn.subst_shift,subst_size,subst_multiplicativeRow]
ipra_subst commutingTest [Syn.shift_subst,Syn.subst_shift,subst_size,subst_matEq,subst_matMul,
  subst_inst2]

theorem multiplicativeAction.atIndex (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (hx : Γ ⊢[PRAAx] lt X (size q m m)) (hz : Γ ⊢[PRAAx] lt Z (size q m m)) :
    Γ ⊢[PRAAx] matEq (inst2 A (mul q m m m X Z) y)
      (matMul (inst2 A X y) (inst2 A Z y) d d d) d d := by
  ipra_specialize act at X as row with [hx] using [multiplicativeAction,subst_size,
    subst_multiplicativeRow]
  ipra_elim row at Z with [hz] using [multiplicativeRow,subst_size,subst_matEq,subst_inst2,
    subst_mul,subst_matMul]

theorem commutingTest.atIndex (comm : Γ ⊢[PRAAx] commutingTest A q m d y F)
    (hx : Γ ⊢[PRAAx] lt X (size q m m)) :
    Γ ⊢[PRAAx] matEq (matMul F (inst2 A X y) d d d) (matMul (inst2 A X y) F d d d) d d := by
  ipra_elim comm at X with [hx] using [commutingTest,subst_size,subst_matEq,subst_matMul,subst_inst2]

def actionArgs (c F d y : PTm n) := pairT c (pairT F (pairT d y))

ipra_subst actionArgs [subst_pairT]

def traceTable (A : PTm 2) : PTm 2 :=
  let row := sndT (var 1)
  let args := sndT row
  multiply (fstT (var 1)) (test (fstT row) (inst2 A (var 0) (sndT args)) (fstT args))

theorem traceTable_at (A : PTm 2) (c F d y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceTable A) i (actionArgs c F d y) ≐ multiply c (test F (inst2 A i y) d) := by
  ipra_eval! [traceTable,actionArgs,subst_multiply,subst_test,subst_inst2]

theorem traceTable.product (c F : PTm n) (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (hx : Γ ⊢[PRAAx] lt X (size q m m)) (hz : Γ ⊢[PRAAx] lt Z (size q m m)) :
    Γ ⊢[PRAAx] inst2 (traceTable A) (mul q m m m X Z) (actionArgs c F d y) ≐
      multiply c (test F (matMul (inst2 A X y) (inst2 A Z y) d d d) d) :=
  (traceTable_at A c F d y _).eqTrans (multiply_congr (.eqRefl c)
    (matTrace_congr_matEq (matMul_congr_right F d d d (multiplicativeAction.atIndex act hx hz))))

theorem traceTable.swap (c : PTm n) (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A q m d y F)
    (hx : Γ ⊢[PRAAx] lt X (size q m m)) (hz : Γ ⊢[PRAAx] lt Z (size q m m)) :
    Γ ⊢[PRAAx] inst2 (traceTable A) (mul q m m m X Z) (actionArgs c F d y) ≐
      inst2 (traceTable A) (mul q m m m Z X) (actionArgs c F d y) :=
  ipra_chain [traceTable.product c F act hx hz,
    multiply_congr (.eqRefl c) (test_products_intertwine (inst2 A Z y) (commutingTest.atIndex comm hx)),
    ← traceTable.product c F act hz hx]

theorem traceTable.central (c : PTm n) (act : Γ ⊢[PRAAx] multiplicativeAction A q m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A q m d y F) :
    Γ ⊢[PRAAx] centralUnits (traceTable A) q m (actionArgs c F d y) := by
  unfold centralUnits centralUnitRow
  ipra_enter [hx,_tx,hz,_tz] with [act,comm] using [subst_multiplicativeAction,subst_commutingTest,
    subst_size,subst_frameTest,subst_rationalEq,subst_inst2,subst_mul,subst_actionArgs]
  ipra_scope [i,j] _ _ shifting [c]
  exact rationalEq_of_eq (traceTable.swap c' act comm hx hz)

#print axioms multiplicativeAction.atIndex
#print axioms commutingTest.atIndex
#print axioms traceTable_at
#print axioms traceTable.product
#print axioms traceTable.swap
#print axioms traceTable.central

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
