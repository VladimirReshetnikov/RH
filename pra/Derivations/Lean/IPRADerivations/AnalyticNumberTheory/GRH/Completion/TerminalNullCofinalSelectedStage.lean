import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalRowReading

/-! # The marked or unmarked stage of one lift

Choosing the short route changes the marks and adds the orbit
correction. All routes keep the same counts and rank. Their stage
guards follow from the active prime and the filling. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute

open_ipra
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_imp_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalNullFrame (PrimeStage)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open TerminalOriginalPrimeExponent (SourceData)
open Totient (phi)

def selected (z : SourceData) (p j W : PTm 1) (route : LiftRoute) : PrimeStage 1 :=
  let a := route.stage z p j
  let i := half (OppositeOrder.order p z.modulus)
  { a with marks := match route with
    | marked => (a.shortStage z.lifts i W).marks
    | _ => zero }

def correction (z : SourceData) (p j W V : PTm 1) (route : LiftRoute) : PTm 1 → PTm 1 :=
  match route with
  | marked => multiply ((route.stage z p j).orbitCorrection z.lifts (half (OppositeOrder.order p z.modulus)) W V)
  | _ => id

variable {M : PRAModel} {x : M.V}

theorem selected_valid (s : Inputs) (u t B P p j W r V G Z : PTm 1) (route : LiftRoute)
    (cfg : activeData s u t B P p ∈ theory M x)
    (hj : lt j (data s u t B P).lifts ∈ theory M x) :
    let z := data s u t B P
    let a := route.selected z p j W
    route.applies z p ∈ theory M x →
    tableBounds V r (phi z.conductor) a.rank ∈ theory M x →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ theory M x →
    (a.atTrace r V G Z).valid ∈ theory M x := by
  intro z a mode columns hist
  have facts := ipra_fact [cfg,hj,columns,hist] =>
    fixed_stage s u t B P p j W r V G Z cfg hj
      (.ofTrace z p (rankIncrement u) j (halfGap u) r V G Z columns hist) columns hist
  simp only [mem_and_iff,mem_imp_iff] at facts
  obtain ⟨_,_,ram,inert⟩ := facts
  cases route with
  | ramified => exact (ram mode).1
  | ordinary | marked => exact (inert mode.1).1
  | auxiliary => exact (inert mode).1

theorem factor_of_selected (Ω : Set (Fm PTm 1)) (z : SourceData) (p j y S r V G Z n W : PTm 1)
    (F : PTm 2) (route : LiftRoute) :
    let a := route.selected z p j W
    tableBounds V r (phi z.conductor) a.rank ∈ Ω →
    exactCounts V a.counts (phi z.conductor) a.rank ∈ Ω →
    reads Ω (a.atTrace r V G Z) S r V G Z n F y (route.correction z p j W V) →
    route.factor Ω z p j y := by
  intro a columns hist row
  refine ⟨S,r,V,G,Z,n,W,F,columns,hist,?_⟩
  cases route <;> exact row

#print axioms selected_valid
#print axioms factor_of_selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource.LiftRoute
