import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadZetaRows

/-! The finite Euler-product route to the ordinary dimension comparison. The remaining analytic estimate concerns the actual shell count at each marked row. -/

set_option autoImplicit false
set_option maxHeartbeats 1740000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open NearRowsCofinal (cutoffCoordinate)
open SignedGammaWindowSelection.Grid (scalarAt)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts)
open SpreadNeighborSplitChart (schedule wide pricedRows funded_of_priced)
open SpreadNeighborKronecker (frame)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)

variable {Γ : List (Fm PTm 1)}

def pricedGeometry (s : PrimeRemainderPairedSourceConfiguration.Inputs) (c : Charts) (h V : PTm 1) :=
  let X := cutoffCoordinate
  let k := sourceRank X
  let ρ := rank (nearRank X)
  let f := fullCount (num 18480) X
  let Y₀ := {c.traces with places := f}
  let Y := {Y₀ with split := schedule X (wide Y₀ c.window)}
  let A := {c.atlas with height := succ (k+(two*ρ+one)), params := {c.atlas.params with forms := f}}
  let z := SpreadNeighborCyclotomic.powerBasis (SpreadNeighborTraceReduction.level X)
  let l := SpreadNeighborCyclotomic.height z
  let rows := SpreadNeighborKronecker.height l
  let primal := frame Y (SpreadNeighborCyclotomic.frame z) l
  pricedRows A Y X c.chart rows primal (succ c.seed) c.forward c.inverse c.clearing c.radius
    h V (var 0) (fieldDiscriminant s) (massPower s) k (two*ρ+one)

theorem priced_geometry (s : PrimeRemainderPairedSourceConfiguration.Inputs) (t : PTm 1)
    (c : Charts) (R d L B C h V : PTm 1)
    (high : Γ ⊢[PRAAx] le (num 18480) cutoffCoordinate)
    (pay : Γ ⊢[PRAAx] pricedGeometry s c h V) :
    Γ ⊢[PRAAx] (dimensionStep s t c R d L B C).geometry := by
  have large : Γ ⊢[PRAAx] le (num 18480) (inst1 cutoffCoordinate (var 0)) := by
    simpa only [inst1,cutoffCoordinate,subst_fstT,Syn.subst_var,Matrix.cons_val_zero] using high
  unfold pricedGeometry at pay
  exact funded_of_priced _ _ _ _ _ _ _ _ _ _ _ h V _ _ _ _ _ large pay

theorem dominates.priced_dimension {M : PRAModel} {x : M.V} (g : dominates M x)
    (y : PTm 1) (c : Charts) (R d L B C h V : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let m := dimensionStep r.movingInputs (movingOrder r.tailOrder) c R d L B C
    (pricedGeometry r.movingInputs c h V ⟶ m.counts ⟶ m.conclusion) ∈ theory M x := by
  intro r m
  have high := g.cutoff (num 18480)
  simp only [queryBound,scalarAt,PTm.subst_num] at high
  have use := prepend (g.dimension y c R d L B C) (prepend high (by simp [Uses] : Uses (theory M x) []))
  refine close (maximal M x) use (.impI ((item use 0).wk.impE ?_))
  exact priced_geometry _ _ c R d L B C h V (le_of_lt (item use 1)).wk Prf.hyp0

#print axioms priced_geometry
#print axioms dominates.priced_dimension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
