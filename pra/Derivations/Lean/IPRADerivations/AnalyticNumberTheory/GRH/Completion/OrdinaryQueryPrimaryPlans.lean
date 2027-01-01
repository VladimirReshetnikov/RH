import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPoolGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFrame

/-! # Ordinary RH from primary rank and agreement at a single embedding

Fix a mesh and label for the primary sample. Use its completed right
matrix for both comparisons at one embedding of the fixed field.
The approximation test there has an explicit precision cost. No
nonvanishing hypothesis on the corrected determinant is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 135000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalRankNullityCriterion renaming rank → matrixRank
open OrdinaryMovingTrace (Frame)
open RationalMonicProductResidual (imaginaryUnit)
open TerminalLatticeSource (integers)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (b J μ i : PTm 1)
  (f : Frame) (u v : ColumnChoices)

def primaryConditions (M : PRAModel) (z : M.V) :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let w := a.rightPivots b J μ i f v
  let p := a.signedSquares q b f u w J
  let m := succ p.degreeIndex
  let g := (p.input q b).field
  let Ω := theory M z
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ Ω ∧ integers p.polynomial m ∈ Ω ∧
    TerminalEulerRank.test p.polynomial m ∈ Ω ∧ le one p.support ∈ Ω ∧
    p.fees q b ∈ Ω ∧ p.places q b Ω ∧ a.squareChecks q b J f u w M z ∧
    lt i (succ a.degreeIndex) ∈ Ω ∧ (matrixRank (a.rightPrimary b J μ i f v) (d.rows*d.classes) r ≐ r) ∈ Ω ∧
    g.fieldTest ∈ Ω

def primaryTests (M : PRAModel) (z : M.V) :=
  let q := rankRequest
  let p := a.signedSquares q b f u (a.rightPivots b J μ i f v) J
  a.primaryConditions b J μ i f u v M z ∧
    frameWitness (p.input q b).field (a.rightFrame b J μ i f v) (theory M z)

theorem columns_of_primary (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (tests : a.primaryTests b J μ i f u v M z) :
    a.columnTests rankRequest b J f u (a.rightPivots b J μ i f v) M z := by
  let q := rankRequest
  let w := a.rightPivots b J μ i f v
  let p := a.signedSquares q b f u w J
  let Y := a.rightFrame b J μ i f v
  obtain ⟨⟨unit,int,valid,hs,fees,places,checks,hi,full,field⟩,E,B,R,S,j,hr,grid,hj,near⟩ := tests
  obtain ⟨shape,rankY⟩ := a.right_frame_rank b J μ i f u v gen hx cover hi full checks
  have dims : let d := a.rows rankRequest b
      let g := (p.input q b).field
      g.rowCount = d.rows*d.classes ∧ g.columnCount = d.columns := by
    dsimp only [input,TerminalIndexNorm.input,fixedField,p,signedSquares,rows,initial,profile,seed,q]
    exact ⟨rfl,rfl⟩
  rw [← dims.1,← dims.2] at shape rankY
  refine ⟨unit,int,valid,hs,fees,?_,places,checks⟩
  ipra_derive [int,valid,field,shape,rankY,hr,grid,hj,near]
  exact p.live_of_frame q b Y E B R S j int valid field shape rankY hr grid hj near

#print axioms columns_of_primary

end PoolPlan

theorem rh_of_primary_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J μ i : PTm 1) (f : Frame) (u v : ColumnChoices),
          a.primaryTests b J μ i f u v M z) : RHDerivable := by
  apply rh_of_column_plans
  intro M z gen hx b hb cover
  obtain ⟨a,J,μ,i,f,u,v,tests⟩ := plans M z gen hx b hb cover
  exact ⟨a,J,f,u,a.rightPivots b J μ i f v,a.columns_of_primary b J μ i f u v gen hx cover tests⟩

#print axioms rh_of_primary_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
