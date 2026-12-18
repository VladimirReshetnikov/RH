import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAverageOrbit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCommonBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryMomentClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCutKernel

/-! # Restrict the ordinary reference average to whole orbits

Use the two actual query fields and the place count from the supply.
The same scalar reference estimate covers all sufficiently large cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (columnGram subst_columnGram stableTranslations subst_stableTranslations
  orbitArgs subst_orbitArgs)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field subst_field)
open SpreadSplit.Bessel (selectedRange invariantSelection enoughSelected stable_of_cut trace_of_cut ambient_of_cut gaussianTraceTest subst_gaussianTraceTest)
open SpreadSplit.Bessel.Rows (keep params)
open FinalLevelPlaceCount (fullCount)
open GaussianRationalSyntheticBounds (natCode)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open RationalProjectedEnergy.Regular (ambientBound subst_ambientBound)
open SpreadSplit.Bessel (referenceProduct)
open TerminalJoinNearBound (base)

private theorem cut_rows {n : ℕ} {Γ : List (Fm PTm n)} {w : PTm 2} {q p d f W s r k t : PTm n}
    (a : PTm n) (hq : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] field p d)
    (hk : Γ ⊢[PRAAx] le one k) (hd : Γ ⊢[PRAAx] d ≐ dimension r k)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t)
    (inv : Γ ⊢[PRAAx] invariantSelection w q p r k f t) :
    let z := orbitArgs q p d f W s
    Γ ⊢[PRAAx] stableTranslations keep W s q p d f (params q r k f) (params p r k f) ⋏
      gaussianTraceTest false true (compressionModel true) q p r k f s z a ⋏
      gaussianTraceTest true true (compressionModel false) q p r k f s z a := by
  dsimp only
  ipra_rw [hd] at hq using [subst_field]
  ipra_rw [hd] at hp using [subst_field]
  ipra_rw [hd] at gram using [subst_columnGram,Simultaneous.subst_total]
  ipra_rw [hd] using [subst_stableTranslations,subst_gaussianTraceTest,subst_orbitArgs]
  exact .andI (stable_of_cut hq hp hk h inv)
    (.andI (trace_of_cut false a hq hp gram h) (trace_of_cut true a hq hp gram h))

private theorem cut_moment {n : ℕ} {Γ : List (Fm PTm n)} {w : PTm 2} {q p d f W s r k b t : PTm n}
    (hd : Γ ⊢[PRAAx] d ≐ dimension r k)
    (hq : Γ ⊢[PRAAx] field q (dimension r k)) (hp : Γ ⊢[PRAAx] field p (dimension r k))
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (h : Γ ⊢[PRAAx] selectedRange w W s q p r k f t)
    (inv : Γ ⊢[PRAAx] invariantSelection w q p r k f t)
    (fit : Γ ⊢[PRAAx] enoughSelected w q p r k f t b)
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f)
    (ref : let L := pw b (num 4)
      Γ ⊢[PRAAx] rationalLE (multiply (natCode L) (referenceProduct q p r k f zero zero))
        (natCode (Simultaneous.total q p (dimension r k) f*(L+num 3)))) :
    Γ ⊢[PRAAx] ambientBound W (Simultaneous.total q p d f) s b (Simultaneous.args q p d f) := by
  ipra_rw [hd] at gram using [subst_columnGram,Simultaneous.subst_total]
  ipra_rw [hd] using [subst_ambientBound,Simultaneous.subst_total,Simultaneous.subst_args]
  exact ambient_of_cut hq hp hr hf gram h inv fit ref

variable (r : Request) (v : RegularWitness) (w : PTm 2) (t W s : PTm 1)

def selectedAverageTests :=
  let e := querySpan r v.projection.span
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  columnGram W e.N s ⋏ selectedRange w W s e.q e.p ρ k e.f t ⋏
    invariantSelection w e.q e.p ρ k e.f t ⋏ enoughSelected w e.q e.p ρ k e.f t b

theorem compressionTests_of_cut (a : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] selectedAverageTests r v w t W s) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] compressionTests r v true a W s := by
  let ρ := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have f := query_fields r v hN
  have rows := cut_rows (r := ρ) (k := k) a f.andE₁ f.andE₂ (middle_positive r r.tailOrder)
    (add_comm k (two*ρ+one)) h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂.andE₁
  exact .andI h.andE₁ rows

theorem query_place_positive (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one (fullCount (num 18480) cutoffCoordinate) := by
  rw [← query_modulus r]
  exact (moment_clocks_of_supply r r.tailOrder hN one one one one one one).andE₂.andE₁.andE₂.andE₂.andE₁

theorem moment_of_cut (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] selectedAverageTests r v w t W s) :
    let e := querySpan r v.projection.span
    let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] ambientBound W e.N s b e.args := by
  intro e b
  let a := rank (nearRank cutoffCoordinate)
  let k := sourceRank cutoffCoordinate
  have fields := bessel_fields r v false hN
  dsimp only [selectedAverageTests] at h
  ipra_rcases h as ⟨gram,range,inv,fit⟩
  exact cut_moment (q := e.q) (p := e.p) (d := e.d) (r := a) (k := k) (f := e.f)
    (W := W) (s := s) (b := b) (add_comm k (two*a+one)) fields.andE₁ fields.andE₂.andE₁
    gram range inv fit (width_of_supply r _) (query_place_positive r hN) (reference_ratio r v zero zero hN)

#print axioms compressionTests_of_cut
#print axioms query_place_positive
#print axioms moment_of_cut

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
