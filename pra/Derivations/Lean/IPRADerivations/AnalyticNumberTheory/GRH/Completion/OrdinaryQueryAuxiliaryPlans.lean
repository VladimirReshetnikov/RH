import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySquarePlans

/-! # Installing auxiliary columns in the square quadrature plan

Compile the two square libraries to determine where the supplementary
entries start. The transformations only update polynomial values, so
installing the addresses before these transformations and installing
them at the end produce the same signed tables. -/

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b : PTm 1)

def compileSquares (f : Frame) :=
  let s := (a.fromSquares q b f).fromMatrices q b f
  ((s.fromEdges q b f).fromPaths q b f).fromSums q

def withGenerators (u v : ColumnChoices) : PoolPlan :=
  let d := a.rows q b
  {a with
    left := {a.left with supplement := u.constants q d.columns d.coordinates d.degree}
    right := {a.right with supplement := v.constants q d.columns d.coordinates d.degree}}

def generatorAddresses (u : ColumnChoices) (y : PoolSide) :=
  let d := a.rows q b
  u.addressRows b (a.rank q b) d.columns d.coordinates (length y.values)

variable (f : Frame) (u v : ColumnChoices)

def addressedSquares :=
  let d := a.rows q b
  let c := a.compileSquares q b f
  let V := a.generatorAddresses q b u c.left
  let V' := a.generatorAddresses q b v c.right
  (a.withGenerators q b u v).onLifts q b
    (u.translations d.columns) (a.sumAddresses q b V)
    (v.translations d.columns) (a.sumAddresses q b V')

def signedSquares (J : PTm 1) :=
  let p := ((a.addressedSquares q b f u v).compileSquares q b f).withScalar q J
  {a with left := p.left, right := p.right}

theorem left_signed (J : PTm 1) :
    let d := a.rows q b
    let c := a.compileSquares q b f
    (a.signedSquares q b f u v J).left =
      (u.install q b (a.rank q b) d c.left).withScalar q a.polynomial J d.degree := by
  intro d c
  rfl

theorem right_signed (J : PTm 1) :
    let d := a.rows q b
    let c := a.compileSquares q b f
    (a.signedSquares q b f u v J).right =
      (v.install q b (a.rank q b) d c.right).withScalar q a.polynomial J d.degree := by
  intro d c
  rfl

private theorem short_update (y : PoolPlan) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (l : y.left.constantCodes q (a.rows q b) (a.rank q b) M z)
    (r : y.right.constantCodes q (a.rows q b) (a.rank q b) M z) :
    ({a with left := y.left, right := y.right} : PoolPlan).shortTests q b M z := by
  let p := {a with left := y.left, right := y.right}
  have e : p.initial q b = a.initial q b := by
    unfold initial profile seed
    rfl
  have rows_eq : p.rows q b = a.rows q b := by unfold rows; rw [e]
  have rank_eq : p.rank q b = a.rank q b := by unfold rank; rw [e]
  refine PoolPlan.short_of_constants q p b gen hx hN guard ?_ ?_
  · rw [rows_eq,rank_eq]
    exact l
  · rw [rows_eq,rank_eq]
    exact r

theorem short_of_choices (J : PTm 1) (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) :
    (a.signedSquares q b f u v J).shortTests q b M z := by
  let d := a.rows q b
  let r := a.rank q b
  let c := a.compileSquares q b f
  refine a.short_update q b (a.signedSquares q b f u v J) gen hx hN guard ?_ ?_
  · rw [a.left_signed]
    exact u.constant_codes q b r a.polynomial J d c.left hx cover rfl
  · rw [a.right_signed]
    exact v.constant_codes q b r a.polynomial J d c.right hx cover rfl

#print axioms short_of_choices

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
