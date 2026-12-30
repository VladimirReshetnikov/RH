import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonicFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySharedClock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseAllowance

/-! # Logarithmic savings from the grid and the three level factors

The mesh need only reach the base and the exceptional prime. Using
their reciprocals avoids rounding errors and keeps the horizon
independent of the degree of the determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderHarmonicBound (logNum)
open Primes (prime)
open Products (fact)
open RationalLogarithmRate (under under_congr under_mono power product under_reciprocal_harmonic)
open SpreadColumnBasis (sourceBase sourceDegree)
open TerminalRateCyclicSourceCap (source_fit)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request) (r v e M : PTm 1)

def levelSaving :=
  let z := principalData q q.tailOrder one
  let a := cutoffCoordinate*z.base
  let c := w.factors.price q
  let F := fact c.horizon
  levelCredit q r v e M * logNum c.mesh F z.exceptionPrime +
    num 40*num 4000000*e*v*z.placeCount*a * logNum c.mesh F z.base

def gridSaving :=
  let z := principalData q q.tailOrder one
  let c := w.factors.price q
  let a := cutoffCoordinate*z.base
  let b := sourceBase z.rank z.placeCount (z.conductor*z.twist)
  monus (num 6*sourceDegree z.rank z.placeCount a) (z.base*z.placeCount) *
    logNum c.mesh (fact c.horizon) b

theorem reciprocal_savings
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let F := fact (w.factors.price q).horizon
    Γ ⊢[PRAAx] under one (outsideDivisor q r v e M) F (-ZT.ofNat (w.levelSaving q r v e M)) ⋏
      under one (GaussianWitness.gridReserve q) F (-ZT.ofNat (w.gridSaving q)) := by
  intro F
  let z := principalData q q.tailOrder one
  let c := w.factors.price q
  let a := cutoffCoordinate*z.base
  let j := levelCredit q r v e M
  let k := num 40*num 4000000*e*v*z.placeCount*a
  let d := monus (num 6*sourceDegree z.rank z.placeCount a) (z.base*z.placeCount)
  have hf := factorial_positive (Γ := Γ) c.horizon
  have size := outside_size q r v e M hN guard
  have win := w.factors.price_window q guard
  have clocks := w.principal_bounds q hN guard
  have cert := ((prime_of_supply q q.tailOrder one hN).impI.ofNil.impE guard).andE₂.andE₂
  have hp : Γ ⊢[PRAAx] prime z.exceptionPrime := prime_of_test cert.andE₁
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have fit := source_fit q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) one zero
    src.andE₁ src.andE₂ (le_trans (le_add_right _ _) guard.andE₂.andE₂) (le_refl _)
  have base := fit.andE₂.andE₂.andE₂.andE₂.andE₂
  have hb : Γ ⊢[PRAAx] le one z.base := le_trans base.andE₁ base.andE₂
  have high := under_reciprocal_harmonic (le_trans Common.one_le_two hp.andE₁)
    win.andE₁ win.andE₂.andE₂.andE₁
  have low := under_reciprocal_harmonic hb win.andE₁ clocks.andE₂.andE₂.andE₁
  have both := product hf (power j hf high) (power k hf low)
  have bound : Γ ⊢[PRAAx] under one (pw z.exceptionPrime j * pw z.base k) F
      (-ZT.ofNat (w.levelSaving q r v e M)) := by
    refine under_congr hf ((congrMul (pw_base_one j) (pw_base_one k)).eqTrans (one_mul _))
      (.eqRefl _) (.eqRefl _) ?_ both
    dsimp only [levelSaving,logNum,j,k,a,c,z]
    ipra_ring
  refine .andI (under_mono (.andI (le_refl _) size.andE₁) bound
    (le_congr (one_mul _).eqSymm (Common.mul_one_right' _) size.andE₂)) ?_
  have clock := le_trans (mul_le_mul_left c.mesh (Common.succ_le_succ base.andE₂))
    clocks.andE₂.andE₂.andE₁
  let b := sourceBase z.rank z.placeCount (z.conductor*z.twist)
  have grid : Γ ⊢[PRAAx] under one b F (-ZT.ofNat (logNum c.mesh F b)) :=
    under_reciprocal_harmonic base.andE₁ win.andE₁ clock
  refine under_congr hf (pw_base_one d) (.eqRefl _) (.eqRefl _) ?_ (power d hf grid)
  dsimp only [gridSaving,logNum,d,b,a,c,z]
  ipra_ring

#print axioms reciprocal_savings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
