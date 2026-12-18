import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselProductRatio

/-! # The ordinary windows pay for fourth-power precision

The level inequality already required for the sampled character
has enough room at each prime. The estimate is uniform in the
two arguments of the reference tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open FinalLevelPlaceCount (fullCount)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension)
open SpreadLevelScale (coefficient)
open SpreadLinkChosenPrime (rank)
open SpreadLinkFilling (interval)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSplit.Bessel (referenceProduct reference_product_ratio)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (total)

private theorem fourth (b : PTm 1) {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] two*pw b (num 4) ≐ coefficient b := by
  unfold coefficient
  ipra_pow_eq

variable (r : Request)

theorem reference_room (t : PTm 1) {p : PTm 1}
    (hp : [r.supplyGuard t] ⊢[PRAAx] le two p)
    (lo : [r.supplyGuard t] ⊢[PRAAx] le (pw (cofinalBase r.movingInputs cutoffCoordinate
      (movingOrder t)) (num 10)) p) :
    let b := cofinalBase r.movingInputs cutoffCoordinate (movingOrder t)
    let L := pw b (num 4)
    let f := fullCount (num 18480) cutoffCoordinate
    [r.supplyGuard t] ⊢[PRAAx] le one L ⋏ le ((L+one)*f) (pred p) := by
  intro b L f
  ipra_rcases bessel_level_of_supply r t lo as ⟨hb,_,_,level⟩
  have pos := pw_one_le hb (num 4)
  refine .andI pos (ProductWidths.square_room (K := coefficient b)
    (m := rootModulus r.movingInputs cutoffCoordinate + two *
      dimension (rank (nearRank cutoffCoordinate)) (sourceRank cutoffCoordinate))
    hp pos (le_congr (.eqRefl _) (fourth b) (le_refl _)) ?_)
  exact le_congr (congrMul (.eqRefl _) (add_assoc _ _ _)) (.eqRefl _) level

theorem reference_ratio (w : RegularWitness) (u v : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    let a := rank (nearRank cutoffCoordinate)
    let k := sourceRank cutoffCoordinate
    let b := cofinalBase r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
    let L := pw b (num 4)
    let N := total e.q e.p (dimension a k) e.f
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] rationalLE
      (multiply (natCode L) (referenceProduct e.q e.p a k e.f u v)) (natCode (N*(L+num 3))) := by
  intro e a k b L N
  let s := r.movingInputs
  have h := link_with_fields r r.tailOrder (piStep s) (rootScale s) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have win : [r.supplyGuard r.tailOrder] ⊢[PRAAx] interval b e.q ⋏ interval b e.p :=
    h.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂
  have fields := bessel_fields r w false hN
  have q := reference_room r r.tailOrder (p := e.q) fields.andE₁.andE₁ win.andE₁.andE₁
  have p := reference_room r r.tailOrder (p := e.p) fields.andE₂.andE₁.andE₁ win.andE₂.andE₁
  exact reference_product_ratio (Γ := [r.supplyGuard r.tailOrder]) (L := L)
    (q := e.q) (p := e.p) (r := a) (k := k) (f := e.f) u v q.andE₁ fields.andE₁ fields.andE₂.andE₁ q.andE₂ p.andE₂

#print axioms reference_room
#print axioms reference_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
