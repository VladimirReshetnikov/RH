import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledProductBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPhaseScale

/-! # Using the unused grid power in the phase product

Division by the three level factors and the spare grid power enlarge
the bound available to the prescribed multiplier. The two column
prices and the chosen lift stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 62500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra

open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalGaussianEmbedding (embed scaled_product_bound)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero nonzero_multiply)
open TerminalRateCyclicSourceCap (cyclicCap)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1)

def phaseAllowance :=
  let r := u.phaseRank q
  let v := (u.phaseOrbit q).frame.trace.columns
  pw (gridReserve q*shortNum q) (e*r) * pw (auxiliaryNum q) (e*monus v r)

def phasePrice :=
  let r := u.phaseRank q
  let v := (u.phaseOrbit q).frame.trace.columns
  bounded (embed (divide (u.phaseMultiplier q e) (chosenLift q v e)))
    (u.phaseDivisor q e * u.phaseAllowance q e) (frameDen q r v e)

theorem phase_allowance (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let r := u.phaseRank q
    let v := (u.phaseOrbit q).frame.trace.columns
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (pw (u.phaseScale q) (e*r)*u.phaseAllowance q e)
      (frameNum q r v e) := by
  intro r v
  let z := TerminalGainCofinalSource.data q.movingInputs cutoffCoordinate
    (movingOrder q.tailOrder) zero zero
  let R := gridReserve q
  let S := u.phaseScale q
  have reserve := (u.grid_reserve q hN).andE₂.andE₁
  have cap := (RationalCyclicAction.integer_cap (Γ := [q.supplyGuard q.tailOrder])
    (cosetAllowance q) z.placeCount).andE₁
  have step : [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (S*(R*shortNum q)) (shortCapNum q) := by
    have h := mul_le_mul_right (shortNum q) (mul_le_mul_right (pw (two+two) z.placeCount) reserve)
    refine le_congr ?_ (congrMul cap.eqSymm (.eqRefl _)) h
    change _ ⊢[PRAAx] _ ≐ u.gridScale q*u.gridScale q*pw (two+two) z.placeCount *
      (gridReserve q*shortNum q)
    ipra_ring
  have h := mul_le_mul_right (pw (auxiliaryNum q) (e*monus v r)) (pw_le_pw (e*r) step)
  exact le_congr ((congrMul (pw_mul_bases _ _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _))
    (.eqRefl _) h

theorem phase_bound
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (price : Γ ⊢[PRAAx] u.phasePrice q e) :
    let v := (u.phaseOrbit q).frame.trace.columns
    let Q := multiply (u.phaseQuotient q e) (u.phaseMultiplier q e)
    Γ ⊢[PRAAx] nonzero Q ⋏ shortProductBound q (u.phaseRank q) v e Q := by
  intro v Q
  let r := u.phaseRank q
  let cap := cyclicCap q.movingInputs cutoffCoordinate (movingOrder q.tailOrder)
  have hq := (u.phase_quotient_orders q e hN guard PhiLower.prime_two).andE₁
  refine .andI (nonzero_multiply hq (u.phase_multiplier_nonzero q e)) ?_
  have ht := (outside_size q r v e (u.phaseOrbit q).M hN guard).andE₁
  have hd : Γ ⊢[PRAAx] le one (shortCapDen q) :=
    Common.one_le_mul _ _ (denominator_positive cap) (denominator_positive (shortSample q))
  have hb : Γ ⊢[PRAAx] le one (frameDen q r v e) :=
    Common.one_le_mul _ _ (pw_one_le hd _) (pw_one_le (auxiliary_sample_ratio q).andE₁.andE₂ _)
  exact scaled_product_bound ht hb ((u.phase_power_scale q e hN).impI.ofNil.impE guard)
    price ((u.phase_allowance q e hN).impI.ofNil.impE guard)

#print axioms phase_allowance
#print axioms phase_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
