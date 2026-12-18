import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySeeds
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCodeRank

/-! # Two single-prime rank bounds for the ordinary coefficient tests

The rank test at either prime uses only the seed matrix on that
one group. Tensoring with the identity at the other prime supplies
the full seed family in the order used by the regular action. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open RationalIndependentColumns (selectedRank)
open RationalMatrixAlgebra (identityMat)
open RationalProjectedEnergy.Regular (Span liftLeft liftRight covers coversOrbit_of_fraction
  fraction_left fraction_right)
open SpreadRamifiedIndex (RegularWitness)
open SpreadSingular (field)

variable (r : Request) (w : RegularWitness) (v : SeedPair)

def SeedPair.extend (v : SeedPair) (e : Span 1) : SeedPair where
  W := liftLeft e.q e.p e.d e.f v.W v.j
  j := v.j * Tuple.total e.p e.d e.f
  Y := liftRight e.q e.p e.d e.f v.Y v.k
  k := Tuple.total e.q e.d e.f * v.k

def localRanks :=
  let e := querySpan r w.projection.span
  let A := Tuple.total e.q e.d e.f
  let B := Tuple.total e.p e.d e.f
  covers (seedScale r) A (selectedRank (identityMat A) v.W A v.j) ⋏
    covers (seedScale r) B (selectedRank (identityMat B) v.Y B v.k)

/-- The full coordinate basis at each prime. Neither basis uses the
Gaussian source, and the second prime enters only in the extension. -/
def coordinateSeeds : SeedPair :=
  let e := querySpan r w.projection.span
  let A := Tuple.total e.q e.d e.f
  let B := Tuple.total e.p e.d e.f
  ⟨identityMat A, A, identityMat B, B⟩

theorem coordinate_ranks {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] localRanks r w (coordinateSeeds r w) :=
  .andI (RationalProjectedEnergy.Regular.covers_identity _ _)
    (RationalProjectedEnergy.Regular.covers_identity _ _)

#print axioms coordinate_ranks

theorem query_fields (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let e := querySpan r w.projection.span
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] field e.q e.d ⋏ field e.p e.d := by
  intro e
  have link := link_with_fields r r.tailOrder (piStep r.movingInputs) (rootScale r.movingInputs) hN
    (le_add_right _ _) (Common.one_le_succ _)
  have lo := link.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁.andE₁
  have hd := (bessel_level_of_supply r r.tailOrder lo).andE₂.andE₂.andE₁
  have pos : [r.supplyGuard r.tailOrder] ⊢[PRAAx] le one e.d :=
    le_congr (.eqRefl _) (add_comm _ _) (le_trans Common.one_le_two hd)
  have h := link.andE₁
  exact .andI (.andI h.andE₁.andE₁ (.andI pos h.andE₁))
    (.andI h.andE₂.andE₁ (.andI pos h.andE₂))

theorem seedRanks_of_local (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] seedRanks r w (v.extend (querySpan r w.projection.span)) := by
  have fld := query_fields r w hN
  have hq := fld.andE₁.andE₁
  have hp := fld.andE₂.andE₁
  let e := querySpan r w.projection.span
  exact .andI (coversOrbit_of_fraction (Tuple.total_pos e.d e.f hq) h.andE₁
    (fraction_left hq hp (le_refl _)))
    (coversOrbit_of_fraction (Tuple.total_pos e.d e.f hp) h.andE₂
      (fraction_right hq hp (le_refl _)))

theorem coefficients_of_local_ranks (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] localRanks r w v) :
    let a := withSeeds r w (v.extend (querySpan r w.projection.span))
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] (onGroup r a).projection.coefficients r.movingInputs
      (OrdinaryInvolutionQueryRule.Request.movingOrder r.tailOrder) :=
  coefficients_of_ranks r w _ hN (seedRanks_of_local r w v hN h)

#print axioms query_fields
#print axioms seedRanks_of_local
#print axioms coefficients_of_local_ranks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
