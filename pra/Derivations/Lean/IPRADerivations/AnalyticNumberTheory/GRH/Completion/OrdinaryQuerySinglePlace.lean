import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorSeeds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalSeeds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselAggregate

/-! # Two one-place projectors at an ordinary prime

Form a seed from words with every place allowed and at least one
marked place. The prime window provides the level and place bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open Primes (prime)
open RationalIdempotentBasis renaming rank → matrixRank
open RationalIndependentColumns (complement)
open RationalProjectedEnergy.Regular (covers tensorSeeds tensorSeeds_cover aggregate_count)
open RationalTensorPower (nested aggregate)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field tuple_total subst_survivors)
open SpreadSplit.Bessel (allowedMass goodMass rank_of_coverage)

variable (r : Request)

def singlePlace (p d A C : PTm 1) :=
  let x := cutoffCoordinate
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let M := rootModulus r.movingInputs x
  let m := Tuple.total p d one
  nested A C m ⋏ le (allowedMass p ρ k M) (matrixRank A m) ⋏
    le (goodMass p ρ k one M) (matrixRank C m)

theorem coverage_of_bounds {p d A C : PTm 1}
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] prime p)
    (window : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      interval (cofinalBase r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)) p)
    (eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      d ≐ dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate)) :
    let Γ := [r.supplyGuard r.tailOrder]
    let x := cutoffCoordinate
    let ρ := rank (nearRank x)
    let k := sourceRank x
    let M := rootModulus r.movingInputs x
    let m := Tuple.total p d one
    (Γ ⊢[PRAAx] nested A C m) →
    ((Γ ⊢[PRAAx] le (allowedMass p ρ k M) (matrixRank A m)) ∨ (Γ ⊢[PRAAx] matrixRank A m ≐ m)) →
    (Γ ⊢[PRAAx] le (goodMass p ρ k one M) (matrixRank C m)) →
    let f := fullCount (num 18480) cutoffCoordinate
    let N := Tuple.total p d f
    Γ ⊢[PRAAx] covers (seedScale r) N (matrixRank (tensorSeeds p d f A C) N) := by
  intro Γ x ρ k M m sub all marked f N
  let b := cofinalBase r.movingInputs x (movingOrder r.tailOrder)
  let R := matrixRank (complement (aggregate A C m f) (pw m f)) (pw m f)
  ipra_rcases bessel_level_of_supply r _ window.andE₁ as ⟨hb,hm,hd,level⟩
  have hd' := le_congr (.eqRefl _) eq.eqSymm (le_trans Common.one_le_two hd)
  have fld : Γ ⊢[PRAAx] field p d := .andI hp.andE₁ (.andI hd' hp)
  have size : Γ ⊢[PRAAx] m ≐ SpreadSingular.survivors p (dimension ρ k) one := by
    refine (tuple_total one fld).eqTrans ?_
    ipra_rw [eq] using [subst_survivors]
  have total := aggregate_count f sub
  have rate := rank_of_coverage p ρ k f A C m R b M hp hb hm hd size sub all marked
    (le_congr (.eqRefl _) total (le_refl _)) level (places_of_supply r _ window.andE₂)
  refine tensorSeeds_cover hp.andE₁ sub ?_
  apply Common.mul_cancel_le Common.one_le_two
  change Γ ⊢[PRAAx] le (two*(two*pw b (num 8)*R)) (two*pw m f)
  exact le_congr (by unfold coefficient; ipra_pow_eq) (mul_comm _ _) rate.andE₂

theorem coverage_at_window {p d A C : PTm 1}
    (hp : [r.supplyGuard r.tailOrder] ⊢[PRAAx] prime p)
    (window : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      interval (cofinalBase r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)) p)
    (eq : [r.supplyGuard r.tailOrder] ⊢[PRAAx]
      d ≐ dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate))
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] singlePlace r p d A C) :
    let f := fullCount (num 18480) cutoffCoordinate
    let N := Tuple.total p d f
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] covers (seedScale r) N (matrixRank (tensorSeeds p d f A C) N) := by
  exact coverage_of_bounds r hp window eq h.andE₁ (.inl h.andE₂.andE₁) h.andE₂.andE₂

/-- The two allowed projectors and their primitive parts. -/
structure PlacePair where
  leftAllowed : PTm 1
  leftMarked : PTm 1
  rightAllowed : PTm 1
  rightMarked : PTm 1

namespace PlacePair

variable (v : PlacePair) (w : RegularWitness)

def seeds : SeedPair :=
  let e := querySpan r w.projection.span
  ⟨tensorSeeds e.q e.d e.f v.leftAllowed v.leftMarked, Tuple.total e.q e.d e.f,
   tensorSeeds e.p e.d e.f v.rightAllowed v.rightMarked, Tuple.total e.p e.d e.f⟩

def tests :=
  let e := querySpan r w.projection.span
  singlePlace r e.q e.d v.leftAllowed v.leftMarked ⋏
    singlePlace r e.p e.d v.rightAllowed v.rightMarked

theorem ranks (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] v.tests r w) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w (v.seeds r w) := by
  let e := querySpan r w.projection.span
  let s := r.movingInputs
  let b := cofinalBase s cutoffCoordinate (movingOrder r.tailOrder)
  have link := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b e.q ⋏ interval b e.p :=
    link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (coverage_at_window r link.andE₁.andE₁ win.andE₁ (add_comm _ _) h.andE₁)
    (coverage_at_window r link.andE₁.andE₂ win.andE₂ (add_comm _ _) h.andE₂)

end PlacePair

#print axioms coverage_at_window
#print axioms PlacePair.ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
