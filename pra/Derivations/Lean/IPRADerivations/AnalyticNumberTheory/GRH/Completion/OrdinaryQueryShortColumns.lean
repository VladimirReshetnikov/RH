import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisIntegerReadout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSourceBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGeneratedSource

/-! # Short integer columns in the ordinary filling space

The real source has twice the Gaussian width. Its ramified part
retains at least the Gaussian width, with the stronger fractional
estimate given by the actual prime selection. Only the cell shape
and numerical guards from the source are needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalCyclicAction (bound)
open RationalFullRankSolver (fullColumns)
open RationalIndependentColumns (columnCap)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matMul)
open SpreadColumnBasis (unitReadout readoutRows measured_columns sourceBound)
open SpreadRamifiedIndex (interior)
open TerminalJoinNearBound (base)

variable (u : GaussianWitness) (r : Request)

def sourceShape :=
  let w := projected r ((u.generated r).weighted.model r)
  le one w.M ⋏ le one w.projection.width ⋏
    w.orbit.sourceShape r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)

theorem short_columns (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.sourceShape r) :
    let S := r.movingInputs
    let t := movingOrder r.tailOrder
    let D := fieldDiscriminant S
    let w := (projected r ((u.generated r).weighted.model r)).orbit
    let a := w.src
    let b := base S cutoffCoordinate t
    let z := interior S cutoffCoordinate t D
    let f := w.sourcePlaces S t D
    let m := readoutRows a.shape a.rows a.cell f z a.classes
    let L := unitReadout a.shape a.rows a.cell a.size f z a.classes
    let j := w.sourceRank S t D
    let Y := matMul L (w.sourcePivots S t D) m (u.s*two) j
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one j ⋏ le u.s j ⋏
      le (pw b (num 8)*(u.s*two)) (pw b (num 8)*j+u.s*two) ⋏
      fullColumns Y m j ⋏ integerRect Y m j ⋏
      columnCap (identityMat m) Y m j (bound (natCode (sourceBound a.size f a.height a.box)) f) := by
  intro S t D w a b z f m L j Y
  dsimp only [sourceShape] at h
  ipra_rcases h as ⟨hM,width,shape⟩
  have field := field_of_supply r r.tailOrder hN
  have supply : [r.supplyGuard r.tailOrder] ⊢[PRAAx] r.supplyGuard r.tailOrder := Prf.hyp0
  have basis := w.source_basis S t D (query_modulus r) (r.supply_sources r.tailOrder)
    supply.andE₂.andE₂ supply.andE₂.andE₁ (.andI field.andE₁ field.andE₂.andE₁) hM width shape
  ipra_rcases basis as ⟨pos,half,loss,ind,_,cap,tests⟩
  have hs : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le u.s j :=
    Common.mul_cancel_le Common.one_le_two (le_congr (mul_comm u.s two) (.eqRefl _) half)
  dsimp only [SpreadRamifiedIndex.OrbitWitness.sourceShape] at shape
  ipra_rcases shape as ⟨hc,ht,_,_,dim,_,_⟩
  exact .andI pos (.andI hs (.andI loss (measured_columns hc ht dim ind cap tests)))

#print axioms short_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
