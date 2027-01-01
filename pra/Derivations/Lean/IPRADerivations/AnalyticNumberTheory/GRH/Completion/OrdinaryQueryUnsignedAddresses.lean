import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftPlans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnsignedPool

/-! # Sharing the root grid between two signed libraries

Compute the precision from the signed determinant plan. Add the cost
of signing both tables to the refinement. This leaves only estimates
for the two unsigned tables at their actual lift addresses. -/

set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 118000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open TerminalLatticeSource (observed)

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J : PTm 1)

def withScalar : PoolPlan :=
  let m := succ a.degreeIndex
  {a with
    left := a.left.withScalar q a.polynomial J m
    right := a.right.withScalar q a.polynomial J m}

/-- The plan `a` has its final signed tables. The side `y` holds the
original unsigned table with its lift addresses installed. -/
def signCost (y : PoolSide) :=
  let c := a.fee q b
  let d := a.rows q b
  let v := monus d.columns (a.rank q b)
  let δ := columnPrecision q (succ a.grid) c.mesh c.horizon v d
  y.signCost q a.polynomial J d.degree δ

def unsignedTest (extra refinement : PTm 1) (M : PRAModel) (z : M.V) (f : Frame)
    (y : PoolSide) (G V : PTm 1) :=
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  y.unsignedEstimates q M z w (succ a.grid) c.mesh c.horizon b f a.polynomial μ (a.requested q b extra) J G V

theorem lift_of_unsigned (extra refinement : PTm 1) (f : Frame) (y : PoolSide) (G V : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z)
    (rank : TerminalEulerRank.test a.polynomial (succ a.degreeIndex) ∈ theory M z)
    (square : imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ theory M z)
    (fine : le (a.signCost q b J y) refinement ∈ theory M z)
    (checks : a.unsignedTest q b J extra refinement M z f y G V) :
    a.liftTest q b extra refinement M z f (y.withScalar q a.polynomial J (succ a.degreeIndex)) G V := by
  let μ := a.mesh q b extra refinement
  let d := a.rows q b
  let w := framedOrbit q a.grid a.powerIndex a.degreeIndex zero
    {d with generator := observed a.polynomial d.degree μ}
  let c := a.fee q b
  have mesh : le (a.signCost q b J y) μ ∈ theory M z :=
    ipra_fact [fine] => le_trans fine (le_add_left _ _)
  exact y.estimates_of_unsigned q w (succ a.grid) c.mesh c.horizon b f a.polynomial μ
    (a.requested q b extra) J G V hN guard (of_derivation .nil (Common.one_le_succ a.grid))
    rank square (of_derivation .nil (.eqRefl _)) checks mesh

#print axioms lift_of_unsigned

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.PoolPlan
