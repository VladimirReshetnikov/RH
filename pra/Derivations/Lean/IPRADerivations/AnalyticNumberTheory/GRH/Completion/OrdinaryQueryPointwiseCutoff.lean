import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutoffBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitPointwise
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # A cutoff estimate on the filtered ordinary residue matrices

Enumerate any decidable subset of the simultaneous matrix codes.
Only the error at each unlisted output needs to be bounded.
The ordinary supply gives the scale and absorbs the output count. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.OrbitTests
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (count count_le)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)

def residueCapacity (r : Request) (t : PTm 1) :=
  let s := r.movingInputs
  let x := cutoffCoordinate
  let j := movingOrder t
  let f := fullCount (num 18480) x
  let b := cofinalBase s x j
  let M := progressionModulus s.leftModulus s.twist x
  let width := windowWidth s x j
  let q := first s.twist M b width
  let p := second s.twist M b width
  let ρ := rank (nearRank x)
  let k := sourceRank x
  let d := k+(two*ρ+one)
  pw (q*p) (d*d*f)

def cutoffScale (r : Request) (t : PTm 1) :=
  let x := cutoffCoordinate
  let b := cofinalBase r.movingInputs x (movingOrder t)
  pw b (pw (sourceRank x) (num 3)*fullCount (num 18480) x)

theorem pointwise_cutoff (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (U F L : PTm 2) (G H A N m s K y w R x I : PTm 1) :
    let b := cofinalBase r.movingInputs cutoffCoordinate (movingOrder t)
    [r.supplyGuard t] ⊢[PRAAx] le N (residueCapacity r t) ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      pointwiseDefect U F L G H A N m s K y w R x (cutoffScale r t) I ⟶
      cutoffBound U F L G H A N m s K y w R x b I := by
  intro b
  have clocks := moment_clocks_of_supply r t hN one one one one one one
  have hb : [r.supplyGuard t] ⊢[PRAAx] le one b :=
    le_trans Common.one_le_two clocks.andE₂.andE₁.andE₁
  have scale : [r.supplyGuard t] ⊢[PRAAx] le one (cutoffScale r t) := pw_one_le hb _
  have budget := cutoff_budget_of_supply r t hN
  ipra_enter [cap,hs,hp,bound] with [budget,scale]
  exact cutoff_of_pointwise hs hp scale (le_trans (mul_le_mul_left _ cap) budget) bound

theorem filtered_cutoff (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (keep U F L : PTm 2) (z G H A m s K y w R x I : PTm 1) :
    let N := count keep (residueCapacity r t) z
    let b := cofinalBase r.movingInputs cutoffCoordinate (movingOrder t)
    [r.supplyGuard t] ⊢[PRAAx] symmetric H s ⟶ positivePivots H s ⟶
      pointwiseDefect U F L G H A N m s K y w R x (cutoffScale r t) I ⟶
      cutoffBound U F L G H A N m s K y w R x b I :=
  (pointwise_cutoff r t hN U F L G H A _ m s K y w R x I).impE (count_le keep _ z)

#print axioms pointwise_cutoff
#print axioms filtered_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
