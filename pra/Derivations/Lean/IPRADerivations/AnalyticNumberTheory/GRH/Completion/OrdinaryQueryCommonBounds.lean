import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRankCases
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitCommonBounds

/-! # Apply the common error bound at the ordinary query

The supply guard puts the near rank above two. Thus the first
positive width occurs among the tested leading blocks, as required
to exclude scalar translates in the open case. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Slots
  (space transports adjointOn)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy (OrbitTests)
open LeanProofs.IPRA.Analysis.RationalSymmetricFactorization (symmetric positivePivots)
open SpreadLinkFilling (bessel range)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadNeighborQuarter (Charts)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase windowWidth)
open PrincipalLevelModulus (progressionModulus)
open PrimeRemainderAdmissibleRanks (nearRank)
open SpreadBesselScale (sourceRank)
open SpreadLinkChosenPrime (rank)
open SpreadLinkPrincipal (first second)
open FinalLevelPlaceCount (fullCount)

theorem width_of_supply (r : Request) (t : PTm 1) :
    [r.supplyGuard t] ⊢[PRAAx] le one (rank (nearRank cutoffCoordinate)) := by
  let X := cutoffCoordinate
  have src := r.supply_sources t
  have hx := (SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large t)).andE₂.andE₂.andE₁
  have large : [r.supplyGuard t] ⊢[PRAAx] le two X := by ipra_le! with [hx]
  have sq := (PrimeRemainderAdmissibleRanks.admissible_rank_bounds X
    (le_trans Common.one_le_two large)).andE₁
  have e := SpreadLinkChosenPrime.near_rank X large
  ipra_rcases lt_or_le zero (rank (nearRank X)) as pos | smallRank with [e,hx,sq]
  · exact pos
  have zeroRank := le_antisymm smallRank (zero_le _)
  have read := e
  unfold SpreadLinkRatio.lifts at read
  ipra_rw [zeroRank,mul_zero,zero_add] at read
  have small := le_trans hx (le_congr (.eqRefl _) (congrMul read read) sq)
  exact le_lt_absurd _ small (by ipra_le!)

theorem orbit_from_common (r : Request) (t : PTm 1) (c : Charts)
    (C E C' E' L P U inv F Q : PTm 2) (G H A N m s v y u K w x h J z z' : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    let σ := r.movingInputs
    let X := cutoffCoordinate
    let j := movingOrder t
    let b := cofinalBase σ X j
    let M := progressionModulus σ.leftModulus σ.twist X
    let W := windowWidth σ X j
    let q := first σ.twist M b W
    let p := second σ.twist M b W
    let f := fullCount (num 18480) X
    let ρ := rank (nearRank X)
    let k := sourceRank X
    let d := k+(two*ρ+one)
    let D := succ h
    let J₀ := bessel q p k f ρ D
    let Z := pw (q*p) f*J₀
    let T := OrbitTests.programs C E U F Q G H A N m s b y K w k q ρ f d z Z x
    let a := space q d z
    let step := dimensionStep σ j c N s v D J
    [r.supplyGuard t] ⊢[PRAAx] step.geometry ⟶ step.counts ⟶ le one N ⟶
      symmetric H s ⟶ positivePivots H s ⟶
      transports inv C L N q d f u a ⟶ transports inv E P N q d f u a ⟶
      adjointOn L P N q d f a ⟶
      OrbitTests.commonBounds C E C' E' U F Q G H A N m s v b y K w k q p ρ f d z z' Z x (J₀*s) ⟶
      T.check U inv G H A N m s v b y u := by
  intro σ X j b M W q p f ρ k d D J₀ Z T a step
  have fields := fields_of_supply r t hN
  have hr := le_trans Common.one_le_two fields.andE₂.andE₁
  have hM := Common.one_le_mul q p (le_trans Common.one_le_two fields.andE₁.andE₁) hr
  have hZ : [r.supplyGuard t] ⊢[PRAAx] le one Z :=
    Common.one_le_mul _ _ (pw_one_le hM f) (Common.one_le_mul _ _ (Common.one_le_succ h) (pw_one_le hM _))
  have hd : [r.supplyGuard t] ⊢[PRAAx] le one d := le_trans (le_add_left _ _) (le_add_left _ _)
  have width := width_of_supply r t
  have test := orbit_of_supply r t c C E L P U inv F Q G H A N m s v y u K w x h J z hN
  ipra_enter [geom,counts,order,hs,hp,left,right,adj,bounds] with [test,fields,hr,hd,width,hZ]
  have start := (((test.impE geom).impE counts).impE order).impE hs
  have last := (((start.impE hp).impE left).impE right).impE adj
  exact last.impE (OrbitTests.moments_of_common fields.andE₁ hr hd width hZ bounds)

#print axioms width_of_supply
#print axioms orbit_from_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
