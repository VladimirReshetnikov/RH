import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredToleranceBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchReader
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftOperator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPaymentFloor

/-! # One error tolerance for every packet and translate

Only the two external denominators and the number of rows enter
the precision. A nonempty tuple family ensures that the internal
product does not consume any of this allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalMetric (unit_precision subst_squaredTolerance)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (subst_multiply)
open TerminalLiftBranchCost (outputReader output_read)
open TerminalLiftKernel (Program)
open TerminalLiftResidual (error)
open TerminalLiftTuple (count)
open TerminalRateCeiling (top bottom)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)}

def responsePrecision (b J : PTm 1) (L B : ZT 1) :=
  succ b * (bottom J B * bottom J L)

theorem response_budget (P : Program) (R : PTm 2) (d : Data 1) (A T U i j h τ a k W J D y : PTm 1)
    (L B : ZT 1) (reader : P.radix = labelReader R)
    (hJ : Γ ⊢[PRAAx] le one J) (hc : Γ ⊢[PRAAx] le one (count R (var 0) k)) :
    let w := info d A T (var 0)
    let x := observationInput τ a W J D y i j h U w
    let Z := P.singleJet.withRates rates
    let e := read (outputReader (responsePrecision d.rows J L B)) i j h U w
    Γ ⊢[PRAAx] le one e ⋏
      rationalLE (error d.rows one e) (Z.bound (top J L) (bottom J L) x k (top J B) (bottom J B)) := by
  intro w x Z e
  have hr : Γ ⊢[PRAAx] le one (count P.radix x k) := by
    rw [reader]
    have eq := (label_indices R d A T τ a W J D y i j h U (var 0) k zero zero (Γ := Γ)).andE₁
    exact le_congr (.eqRefl _) eq.eqSymm hc
  have room := P.singleJet.bound_floor (pairT τ a) W J D y (extraData i j h U w) k L B hJ hr
  have hq := Common.one_le_mul _ _ (TerminalRateCeiling.paid J B hJ).andE₁.andE₂
    (TerminalRateCeiling.paid J L hJ).andE₁.andE₂
  have unit := unit_precision d.rows _ hq
  have readback : Γ ⊢[PRAAx] e ≐ responsePrecision d.rows J L B :=
    output_read _ d A T U i j h
  refine .andI (le_congr (.eqRefl _) readback.eqSymm unit.andE₁)
    (transitive (rationalLE_congr ?_ (.eqRefl _) unit.andE₂) room)
  unfold error RationalConvexSecants.scale
  ipra_rw [readback] using [subst_multiply,subst_squaredTolerance]

#print axioms response_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftPayload.Family
