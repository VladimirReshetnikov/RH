import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFilteredModels
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBesselIndex

/-! # Counting the sampled translations in the ordinary moment estimate

At the actual cutoff the middle rank is positive and both window
moduli are prime. The retained length is the arithmetic Bessel
factor with the two middle general linear groups. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open ModularArithmetic.ColumnFrames (tupleOrder tuple_order simultaneous_order)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (bessel)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel.Rows (keep length_eq indexFactor length_factor)

variable (r : Request) (w : RegularWitness)

theorem middle_positive (t : PTm 1) :
    [r.supplyGuard t] ⊢[PRAAx] le one (sourceRank cutoffCoordinate) := by
  have src := r.supply_sources t
  have b := SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large t)
  exact (SpreadBesselScale.ranks _ b.andE₂.andE₂.andE₁).andE₂.andE₁

theorem sample_length (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    let k := sourceRank cutoffCoordinate
    let ρ := rank (nearRank cutoffCoordinate)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] Simultaneous.Samples.length keep e.q e.p e.d e.f
      (sampleParameters e e.q) (sampleParameters e e.p) ≐
      bessel e.q e.p k e.f ρ (Tuple.total e.q k e.f * Tuple.total e.p k e.f) := by
  intro e k ρ
  have h := bessel_fields r w false hN
  have hd : [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.d ≐ dimension ρ k :=
    add_comm k (two*ρ+one)
  ipra_rw [hd] using [Simultaneous.Samples.subst_length]
  exact length_eq _ h.andE₁ h.andE₂.andE₁ (middle_positive r _)

theorem sample_orders (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    let k := sourceRank cutoffCoordinate
    let ρ := rank (nearRank cutoffCoordinate)
    let J := Simultaneous.Samples.length keep e.q e.p e.d e.f
      (sampleParameters e e.q) (sampleParameters e e.p)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.N ≐ tupleOrder e.q e.d e.f * tupleOrder e.p e.d e.f ⋏
      J ≐ bessel e.q e.p k e.f ρ (tupleOrder e.q k e.f * tupleOrder e.p k e.f) := by
  intro e k ρ J
  have h := bessel_fields r w false hN
  have hk := middle_positive r r.tailOrder
  have hq := h.andE₁.andE₂.andE₂
  have hp := h.andE₂.andE₁.andE₂.andE₂
  have hd : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one e.d :=
    le_trans hk (le_add_right _ _)
  refine .andI (simultaneous_order _ hq hp hd) ((sample_length r w hN).eqTrans ?_)
  exact congrMul (congrMul (tuple_order _ hq hk) (tuple_order _ hp hk)) (.eqRefl _)

theorem sample_index (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    let k := sourceRank cutoffCoordinate
    let ρ := rank (nearRank cutoffCoordinate)
    let J := Simultaneous.Samples.length keep e.q e.p e.d e.f
      (sampleParameters e e.q) (sampleParameters e e.p)
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.N ≐ J * (indexFactor e.q ρ k e.f * indexFactor e.p ρ k e.f) := by
  intro e k ρ J
  have h := bessel_fields r w false hN
  have hd : [r.supplyGuard r.tailOrder] ⊢[PRAAx] e.d ≐ dimension ρ k :=
    add_comm k (two*ρ+one)
  change _ ⊢[PRAAx] Simultaneous.total e.q e.p e.d e.f ≐ _
  unfold J
  ipra_rw [hd] using [Simultaneous.subst_total,Simultaneous.Samples.subst_length]
  exact length_factor _ h.andE₁ h.andE₂.andE₁ (middle_positive r _)

#print axioms sample_length
#print axioms sample_orders
#print axioms sample_index

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
