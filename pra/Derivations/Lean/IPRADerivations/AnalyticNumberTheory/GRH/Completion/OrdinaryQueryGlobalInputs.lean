import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeneratedSource

/-! # Recover the orbit data before choosing determinant prices

The rank, measurement, Gram and Gaussian size tests only see the
generated source and the local seeds. They provide the orbit data
without using the determinant test. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (gaussianBound)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalJoinNearBound (base)

variable (u : GaussianWitness) (r : Request)

def globalInputs :=
  let v := u.generated r
  let e := v.data.projection.span
  let g := projected r (v.weighted.model r)
  let S := r.movingInputs
  let t := movingOrder r.tailOrder
  localRanks r u.data u.seeds ⋏
    gaussianMeasurements r v.data v.seeds v.W v.s v.models v.args true ⋏
    gaussianMeasurements r v.data v.seeds v.W v.s v.models v.args false ⋏
    retainedGramTest r v.data v.W v.s v.models v.args ⋏
    gaussianBound v.W e.N v.s g.projection.columns (base S cutoffCoordinate t) e.args

theorem orbit_of_gaussian (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (ranks : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r u.data u.seeds)
    (cols : let p := (onGroup r u.weighted.data).projection
      [r.supplyGuard r.tailOrder] ⊢[PRAAx] p.span.reads p.normalized u.W u.s)
    (models : [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianTests r u.data u.seeds
      u.reference u.clock u.W u.s u.models u.args)
    (bound : let g := projected r (u.weighted.model r)
      let e := g.projection.span
      [r.supplyGuard r.tailOrder] ⊢[PRAAx] gaussianBound u.W e.N u.s g.projection.columns
        (base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)) e.args)
    (src : [r.supplyGuard r.tailOrder] ⊢[PRAAx] (projected r (u.weighted.model r)).sourceTests
      r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)) :
    let g := projected r (u.weighted.model r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.orbit.orbitData r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) := by
  intro g
  let w := u.weighted
  have fields := query_fields r u.data hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  let e := (onGroup r w.data).projection.span
  have comparisons := e.gaussian_compressions hq hp cols
  have rows := rows_of_gaussian r (u.data.gaussianModels u.s u.models u.args) u.seeds
    u.reference u.clock u.W u.s u.models u.args hN comparisons.andE₁ comparisons.andE₂
    (rows_of_models r u.data u.seeds u.reference u.clock u.W u.s u.models u.args
      (models_of_gaussian r u.data u.seeds u.reference u.clock u.W u.s u.models u.args models))
  have errors := weighted_of_rows r w.data w.seeds w.reference w.clock hN ranks rows
  have moments := moments_of_weighted r w.data w.seeds w.reference w.clock hN ranks errors
  exact g.orbit_data _ _ _ hq hp moments (e.gaussian_orbit hq hp cols bound) src

#print axioms orbit_of_gaussian

theorem orbit_of_inputs (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (raw : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.rawSource r)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.globalInputs r) :
    let g := projected r ((u.generated r).weighted.model r)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] g.orbit.orbitData r.movingInputs (movingOrder r.tailOrder)
      (fieldDiscriminant r.movingInputs) := by
  intro g
  let v := u.generated r
  let a := querySpan r u.data.projection.span
  have fields := query_fields r u.data hN
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have cols := a.reads_source u.data.projection.scale u.W u.s hq hp
  have src := u.source_of_raw r hN raw
  dsimp only [globalInputs] at h
  ipra_rcases h as ⟨ranks,left,right,residual,bound⟩
  have gram := gram_of_retained r v.data v.seeds v.W v.s v.models v.args hN residual
  have axes : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      axisTests r v.data u.seeds u.reference u.clock v.W u.s u.models u.args := by
    dsimp only [axisTests]
    split
    · exact .andI left (.andI right gram)
    · exact .andI src.andE₂.andE₂.andE₁ (.andI left (.andI right gram))
  have models := gaussian_of_axes r v.data u.seeds u.reference u.clock v.W u.s u.models u.args axes
  exact v.orbit_of_gaussian r hN ranks cols models bound src

#print axioms orbit_of_inputs

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
