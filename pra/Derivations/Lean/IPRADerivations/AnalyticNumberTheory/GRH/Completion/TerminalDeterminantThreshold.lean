import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ThresholdCarry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantValuationRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceGain

/-! # The common prime threshold pays the principal and unit terms

Use the full single-lift gain in each selector. The resulting stack
earns a credit for every unit term. The remaining comparison only
involves the two dimensions, the metric and the auxiliary rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GradedExponential (halfThreshold stack_fee_of_carry)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalGainTranspose (aData gainData)
open TerminalGainPrice (at_variable)
open TerminalSourceGain (scale)

variable {Γ : List (Fm PTm 1)} (z : SourceData)

theorem single_gain_split (p : PTm 1) :
    Γ ⊢[PRAAx] z.singleGain p ≐
      inst2 (principal z) p (var 0) + z.rank*inst2 (units z) p (var 0) := by
  rw [principal_at,units_at]
  simp only [aData,gainData,at_variable]
  exact one_mul _

def stackThreshold (p : PTm 1) := ZT.ofNat z.lifts*z.primeThreshold p

/-- The floor of half the rational loss times the source dimension. -/
def carryCap (p d : PTm 1) :=
  quo (d*inst2 z.signed.neg p (var 0)) (two*scale z)

theorem carry_scale_positive (hZ : Γ ⊢[PRAAx] le one z.baseLogDen) :
    Γ ⊢[PRAAx] le one (two*scale z) :=
  Common.one_le_two_mul _ (Common.one_le_mul _ _
    (Common.one_le_two_mul _ (factorial_positive z.far)) (Common.one_le_mul _ _ hZ hZ))

/-- The index uses d columns and the gain uses h*r. Retain the exact
signed difference even if the two dimensions are in the opposite order. -/
def stackReserve (p h r d : PTm 1) (t g U : ZT 1) :=
  let Y := inst2 z.signed.neg p (var 0)
  let credit := valuationClearing z h*r*z.lifts*z.rank*inst2 (units z) p (var 0)
  zle (ZT.ofNat (d*Y) + ZT.ofNat (scale z)*(ZT.ofNat two*t - g))
    (ZT.ofNat (h*r*Y) + ZT.ofNat two*(U + ZT.ofNat credit))

theorem stack_fee_at_source (p h r d : PTm 1) (t g U : ZT 1)
    (hL : Γ ⊢[PRAAx] le one z.lifts) (hZ : Γ ⊢[PRAAx] le one z.baseLogDen)
    (room : Γ ⊢[PRAAx] stackReserve z p h r d t g U) :
    Γ ⊢[PRAAx] zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
      (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0))
      (stackThreshold z p) (ZT.ofNat (carryCap z p d)) t g) U := by
  have gain := Order.le_of_eq (single_gain_split (Γ := Γ) z p).eqSymm
  have lower : Γ ⊢[PRAAx] zle (ZT.ofNat z.lifts*halfThreshold z.lifts
      (z.baseLogDen*z.baseLogDen) (fact z.far) (z.singleGain p)
      (inst2 z.signed.neg p (var 0))) (stackThreshold z p) := IntOrder.zle_refl _
  exact stack_fee_of_carry (d := d) hL (Common.one_le_mul _ _ hZ hZ)
    (factorial_positive z.far) lower gain
    (Division.mul_quo_le (Common.pos_of_one_le (carry_scale_positive z hZ))) room

#print axioms single_gain_split
#print axioms carry_scale_positive
#print axioms stack_fee_at_source

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
