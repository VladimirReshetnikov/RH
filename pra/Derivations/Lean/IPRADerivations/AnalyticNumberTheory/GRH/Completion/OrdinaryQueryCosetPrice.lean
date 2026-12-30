import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetOrders
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductPrice

/-! # The remaining scalar bound for the measured coset basis

The normalized Gram determinant already pays for the cyclic
differences. The computed multiplier may use the rest of the
source allowance and both sampled rates. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 56500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (bounded)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalGaussianEmbedding (embed)
open RationalNormalForm (denominator_positive)
open RationalPrimeValuation (nonzero nonzero_multiply)
open SpreadColumnBasis (sourceBound)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)} (u : GaussianWitness) (q : Request) (e : PTm 1)

def cosetAllowance :=
  let z := data q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) zero zero
  sourceBound z.rank z.placeCount (z.conductor*z.twist) (cutoffCoordinate*z.base)

def GaussianWitness.cosetPrice :=
  let r := u.measuredRank q
  let v := u.measuredDimension q
  bounded (embed (divide (u.cosetMultiplier q e) (chosenLift q v e)))
    (pw (cosetAllowance q*shortNum q) (e*r) * pw (auxiliaryNum q) (e*monus v r))
    (pw (shortDen q) (e*r) * pw (auxiliaryDen q) (e*monus v r))

theorem GaussianWitness.coset_bound
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (price : Γ ⊢[PRAAx] u.cosetPrice q e) :
    let Q := multiply (u.measuredPower q e) (u.cosetMultiplier q e)
    Γ ⊢[PRAAx] nonzero Q ⋏ shortProductBound q (u.measuredRank q) (u.measuredDimension q) e Q := by
  intro Q
  have h := (Prf.impI (u.measured_power q e hN)).ofNil.impE guard
  have hh := (auxiliary_sample_ratio (Γ := Γ) q).andE₁.andE₂
  refine .andI (nonzero_multiply h.andE₁ (u.multiplier_nonzero q e)) ?_
  exact RationalCyclicAction.product_price (k := cosetAllowance q) (a := shortNum q)
    (u := e*u.measuredRank q) (w := e*monus (u.measuredDimension q) (u.measuredRank q))
    (d := auxiliaryNum q) (denominator_positive (shortSample q)) hh h.andE₂ price

#print axioms GaussianWitness.coset_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
