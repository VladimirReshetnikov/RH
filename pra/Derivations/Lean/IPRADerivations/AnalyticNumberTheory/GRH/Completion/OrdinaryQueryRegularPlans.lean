import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrefixComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRegularReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightFrame

/-! # Ordinary RH with a fixed completion and one primary comparison

Choose the pivot matrix before choosing the mesh. Assume regularity
of the completed right polynomial block. The two primary readings can
then be compared at a single label of a single sufficiently fine mesh.
The right reading itself serves as the common reference. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 130000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ColumnChoices (candidates)
open OrdinaryMovingTrace (Frame)
open RationalMonicProductResidual (imaginaryUnit)
open TerminalLatticeSample (fits)
open TerminalLatticeSource (integers)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (b J A : PTm 1)
  (f : Frame) (u v : ColumnChoices)

def completion :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  u.pivots q b A (candidates q b d.rows) (d.rows*d.classes) r r

def regularConditions (M : PRAModel) (z : M.V) :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let l := a.completion b A u
  let w := a.completion b A v
  let p := a.signedSquares q b f l w J
  let F := a.polynomial
  let m := succ p.degreeIndex
  let Ω := theory M z
  imaginaryUnit F J (succ a.degreeIndex) ∈ Ω ∧ integers p.polynomial m ∈ Ω ∧
    TerminalEulerRank.test p.polynomial m ∈ Ω ∧ le one p.support ∈ Ω ∧
    p.fees q b ∈ Ω ∧ p.places q b Ω ∧ a.squareChecks q b J f l w M z ∧
    (p.input q b).field.fieldTest ∈ Ω ∧ p.right.regularBlock d F r ∈ Ω

def regularTests (M : PRAModel) (z : M.V) :=
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let c := a.compileSquares q b f
  let p := a.signedSquares q b f (a.completion b A u) (a.completion b A v) J
  let F := a.polynomial
  let Ω := theory M z
  a.regularConditions b J A f u v M z ∧
    ∃ E μ i, le (singleGrid p.left p.right d F r E) μ ∈ Ω ∧ lt i d.degree ∈ Ω ∧
      fits true (u.primaryReference q b r F J μ i d c.left) (v.primaryReference q b r F J μ i d c.right)
        (d.rows*d.classes) r E (singleResolution p.left p.right d F r E) ∈ Ω

theorem columns_of_regular (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (h : a.regularTests b J A f u v M z) :
    a.columnTests rankRequest b J f (a.completion b A u) (a.completion b A v) M z := by
  let q := rankRequest
  let d := a.rows q b
  let r := a.rank q b
  let N := d.rows*d.classes
  let B := candidates q b d.rows
  let c := a.compileSquares q b f
  let l := a.completion b A u
  let w := a.completion b A v
  let p := a.signedSquares q b f l w J
  obtain ⟨⟨unit,int,valid,hs,fees,places,checks,field,reg⟩,E,μ,i,fine,hi,near⟩ := h
  have rd : p.rows q b = d := by simp only [p,signedSquares,d,rows,initial,profile,seed]
  have rk : p.rank q b = r := by simp only [p,signedSquares,r,rank,initial,profile,seed]
  have poly : p.polynomial = a.polynomial := by simp only [p,signedSquares]
  refine ⟨unit,int,valid,hs,fees,?_,places,checks⟩
  have step := p.live_of_regular b E μ i gen hx int valid hs field
  dsimp only at step
  rw [rd,rk,poly] at step
  refine step reg fine hi ?_
  intro hk
  let R := singleResolution p.left p.right d a.polynomial r E
  have hR : le one R ∈ theory M z :=
    of_derivation .nil (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have hr := a.rank_fits b hx
  have hv := ipra_fact [hr,hk] => le_trans hr hk
  obtain ⟨left,right⟩ := a.square_ranges b J f l w hx cover checks
  have lu := u.range_of_pivots q b A B N r r d c.left hr hv left
  have lv := v.range_of_pivots q b A B N r r d c.right hr hv right
  have pair := u.pivot_comparison v q true b A B N r a.polynomial J μ μ i i E R d c.left c.right
    gen hx cover ⟨rfl,rfl,rfl,rfl⟩ (of_derivation .nil (a.rows_positive q b)) hi hi hr hk hR lu lv near
  have read : fits true (p.left.reading d a.polynomial r μ i) (p.right.reading d a.polynomial r μ i)
      N d.columns E R ∈ theory M z := by
    rw [a.left_signed q b f l w J,a.right_signed q b f l w J]
    exact pair
  exact read

#print axioms columns_of_regular

end PoolPlan

theorem rh_of_regular_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J A : PTm 1) (f : Frame) (u v : ColumnChoices),
          a.regularTests b J A f u v M z) : RHDerivable := by
  apply rh_of_column_plans
  intro M z gen hx b hb cover
  obtain ⟨a,J,A,f,u,v,h⟩ := plans M z gen hx b hb cover
  exact ⟨a,J,f,a.completion b A u,a.completion b A v,a.columns_of_regular b J A f u v gen hx cover h⟩

#print axioms rh_of_regular_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
