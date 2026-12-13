import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeIdentity

/-! Cancel the translated weight near one. This avoids any
upper bound for a moving reciprocal at the displaced point. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeTransfer

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyModulus multiply_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open TerminalVacuumJacobiSigmaSlopeIdentity (weighted)
open TerminalVacuumJacobiSigmaSlopeQuotient (shifted relativeF relative relative_name)
open TerminalVacuumJacobiSigmaSlopeRate (targetF target target_close)
open TerminalVacuumJacobiSigmaSlopeValue (dualF dual)
open TerminalVacuumJacobiSigmaSlopeWeight (weightF weight weight_close)
open TerminalVacuumJacobiSigmaUnweightedRatio (quotientF)
open TerminalVacuumJacobiSigmaWeightTransfer (working transfer)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "rotRadius" => TerminalVacuumJacobiSigmaSlopeRate.radius
local notation "rotClock" => TerminalVacuumJacobiSigmaSlopeRate.clock
local notation "weightRadius" => TerminalVacuumJacobiSigmaSlopeWeight.radius

def radius (d H t : PTm n) (u v : ZT n) :=
  rotRadius d H (working t) u v + weightRadius d (working t) u v

def clock (m d H t : PTm n) (a b u v : ZT n) :=
  working t+weightRadius d (working t) u v+rotClock m d H (working t) a b

theorem relative_close (m d H t j : PTm n) (a b u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size a b))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t u v)*size a b) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t a b u v) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 relativeF j (relative m d H a b u v)) qone one (unit t) := by
  let p := working t
  let x := weight (two*m) d a b u v
  let y := relative m d H a b u v
  let k := exponent (multiplyModulus weightF relativeF x y) j
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hc : Γ ⊢[PRAAx] le (p+weightRadius d p u v) j := le_trans (le_add_right _ _) late
  have hw := weight_close (two*m) d p k a b u v hN hd
    (le_trans (mul_le_mul_right _ (unit_monotone (le_add_left _ _))) (le_trans small (by ipra_le!)))
    (le_trans (le_trans (le_add_left _ _) hc) (le_add_right _ _))
  have hr := target_close m d H p j a b u v hm hd hH step
    (le_trans (mul_le_mul_right _ (unit_monotone (le_add_right _ _))) small)
    (le_trans (le_add_left _ _) late)
  exact transfer weightF relativeF targetF x y (target m d H a b u v) t j
    (relative_name _ _ _ _ _ _ _ hm hd step) (weighted _ _ _ _ _ _ _ hm hd step)
    (le_trans (le_add_right _ _) hc) hr
    (multiply_canonical dualF quotientF (dual d u v) (shifted m d H a b u v) k) hw

#print axioms relative_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeTransfer
