import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryPlans

/-! # Ordinary RH from square samples and choices of columns

The generator dictionaries and their addresses supply all short-column
bounds. The remaining fixed tests use the signed determinant computed
with those same choices on both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 245000
set_option maxRecDepth 125000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis.RationalMonicProductResidual (imaginaryUnit)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryMovingTrace (Frame)
open RHEndpointUnit (cutoff)
open TerminalLatticeSource (integers)

namespace PoolPlan

variable {M : PRAModel} {z : M.V} (a : PoolPlan) (q : Request) (b J : PTm 1)
  (f : Frame) (u v : ColumnChoices)

def squareChecks (M : PRAModel) (z : M.V) :=
  let h := a.addressedSquares q b f u v
  let s := (h.fromSquares q b f).fromMatrices q b f
  let c := a.compileSquares q b f
  let d := a.rows q b
  let p := a.signedSquares q b f u v J
  let unsigned := h.compileSquares q b f
  ∃ extra refinement : PTm 1,
    let cost := p.edgeCost q b f s.left + p.edgeCost q b f s.right
    let r := p.signCost q b J unsigned.left + p.signCost q b J unsigned.right + (cost + refinement)
    p.squareTest q b J extra r f h.left (u.translations d.columns) (a.generatorAddresses q b u c.left) M z ∧
    p.squareTest q b J extra r f h.right (v.translations d.columns) (a.generatorAddresses q b v c.right) M z

def columnTests (M : PRAModel) (z : M.V) :=
  let p := a.signedSquares q b f u v J
  let m := succ p.degreeIndex
  let Ω := theory M z
  imaginaryUnit a.polynomial J (succ a.degreeIndex) ∈ Ω ∧ integers p.polynomial m ∈ Ω ∧
    TerminalEulerRank.test p.polynomial m ∈ Ω ∧ le one p.support ∈ Ω ∧
    p.fees q b ∈ Ω ∧ p.live q b ∈ Ω ∧ p.places q b Ω ∧
    a.squareChecks q b J f u v M z

private theorem addresses_eq (V : PTm 1) :
    (a.withGenerators q b u v).sumAddresses q b V = a.sumAddresses q b V := by
  unfold sumAddresses rank initial profile seed
  rfl

private theorem signed_eq :
    ((a.addressedSquares q b f u v).compileSquares q b f).withScalar q J =
      a.signedSquares q b f u v J := by
  rfl

theorem square_of_columns (gen : Generated M z) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0))
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) (tests : a.columnTests q b J f u v M z) :
    let c := a.compileSquares q b f
    let k := (a.rows q b).columns
    (a.withGenerators q b u v).squareTests q b J
      (u.translations k) (a.generatorAddresses q b u c.left)
      (v.translations k) (a.generatorAddresses q b v c.right) M z f := by
  intro c k
  obtain ⟨sq,int,rank,hs,fees,live,places,observations⟩ := tests
  have fixed : (a.signedSquares q b f u v J).fixedTests q b M z :=
    ⟨int,rank,hs,a.short_of_choices q b f u v J gen hx cover hN guard,fees,live,places⟩
  unfold squareTests
  rw [a.addresses_eq q b u v,a.addresses_eq q b u v]
  intro h s unsigned p
  have ep : p = a.signedSquares q b f u v J := a.signed_eq q b J f u v
  rw [ep]
  exact ⟨sq,fixed,observations⟩

end PoolPlan

theorem rh_of_column_plans
    (plans : ∀ (M : PRAModel) (z : M.V), Generated M z → dominatesAt M z (var 0) →
      ∀ b, le one b ∈ theory M z → LiftCovered M z b (var 0) →
        ∃ (a : PoolPlan) (J : PTm 1) (f : Frame) (u v : ColumnChoices),
          a.columnTests rankRequest b J f u v M z) : RHDerivable := by
  apply rh_of_square_plans
  intro M z gen hx b hb cover
  have dom : dominates M z := by
    intro k
    have h := hx k
    rw [inst1_var,inst1_var] at h
    exact h
  obtain ⟨a,J,f,u,v,checks⟩ := plans M z gen hx b hb cover
  let c := a.compileSquares rankRequest b f
  let k := (a.rows rankRequest b).columns
  exact ⟨a.withGenerators rankRequest b u v,J,u.translations k,a.generatorAddresses rankRequest b u c.left,
    v.translations k,a.generatorAddresses rankRequest b v c.right,f,
    a.square_of_columns rankRequest b J f u v gen hx cover (le_add_left _ _) (dom.ordinary_supply cutoff) checks⟩

#print axioms PoolPlan.square_of_columns
#print axioms rh_of_column_plans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
