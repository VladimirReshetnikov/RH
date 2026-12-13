import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantDimensions

/-! A single cleared determinant product at each ordinary query suffices. Both the logarithm scale and the common replication factor may depend on the generated model. -/

set_option autoImplicit false
set_option maxHeartbeats 2240000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend item)
open TerminalDeterminantProduct (rank width steps test dimensions at_level)

variable {Γ : List (Fm PTm 1)}

def determinantTest (r : Request) (t B k : PTm 1) :=
  let s := r.movingInputs
  let T := movingOrder t
  test s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k)

theorem scalar_of_determinant (r : Request) (t B k : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [determinantTest r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx]
      scalarAtCutoff11 r.movingInputs (movingOrder t) B := by
  let s := r.movingInputs
  let T := movingOrder t
  have right : r.movingInputs.rightModulus = one := by
    simp only [Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
      NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  have win := (prime_of_supply r t B hN).andE₂.andE₂.andE₂
  have level : [r.supplyGuard t] ⊢[PRAAx] r.supplyGuard t := Prf.hyp0
  have pos : [determinantTest r t B k,le one k,le one B,r.supplyGuard t] ⊢[PRAAx] le one B :=
    Prf.hyp2
  ipra_rcases dimensions s T B k src.wk.wk.wk (r.supply_large t).wk.wk.wk pos Prf.hyp1 as
    ⟨hr,fit,frac,count⟩
  exact at_level s T B (fieldDiscriminant s) (rank s T B k) (width s T B k) (steps s T B k)
    (query_modulus r) right src.wk.wk.wk level.andE₂.andE₂.wk.wk.wk level.andE₂.andE₁.wk.wk.wk
    pos (.andI bounds.andE₁.wk.wk.wk bounds.andE₂.andE₁.wk.wk.wk) win.wk.wk.wk
    hr fit frac count Prf.hyp0

def determinantProducts (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    ∃ B k : PTm 1, le one B ∈ theory M x ∧ le one k ∈ theory M x ∧
      determinantTest r r.tailOrder B k ∈ theory M x

theorem scalar_models_of_products (y : PTm 1) (h : determinantProducts y) : scalarModels y := by
  intro M x gen dom guard
  let r := (ordinary y).actual cutoff y
  obtain ⟨B,k,hB,hk,bound⟩ := h M x gen dom guard
  have use := prepend bound (prepend hk (prepend hB (prepend (dom.ordinary_supply y)
    (by simp [Uses] : Uses (theory M x) []))))
  exact ⟨B,hB,close (maximal M x) use
    (scalar_of_determinant r r.tailOrder B k (le_add_left _ _))⟩

theorem rh_of_determinant_products (first : determinantProducts cutoff)
    (second : determinantProducts (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_models (scalar_models_of_products _ first) (scalar_models_of_products _ second)

#print axioms scalar_of_determinant
#print axioms scalar_models_of_products
#print axioms rh_of_determinant_products

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
