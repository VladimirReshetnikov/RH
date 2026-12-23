import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexProduct

/-! # Reading the exact carry cap on the three source branches

At an ordinary prime both factorials in the quotient cancel.
At the level prime the quotient is an exact product. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open SourceIndexProduct (levelExponent)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit small_zero_at_cutoff level_at zero_outside liftMultiplier)
open TerminalSourceGain (scale)
open private chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)} (z : SourceData)

/-- The multiplier is retained, including at the two special residues. -/
theorem carry_at_ordinary (p d : PTm 1) (hZ : Γ ⊢[PRAAx] le one z.baseLogDen)
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one) :
    Γ ⊢[PRAAx] carryCap z p d ≐
      quo (z.placeCount*(z.near*z.base)*d*(z.baseLogNum*z.baseLogNum)*liftMultiplier z.lifts p)
        (p*(z.baseLogDen*z.baseLogDen)) := by
  have hp := le_trans Common.one_le_two (chosen_guards _ _ _ active).andE₁.andE₁
  have hY := z.cleared_loss p active
  unfold SourceData.halfLoss at hY
  have hD := Common.one_le_mul _ _ hp (Common.one_le_mul _ _ hZ hZ)
  have hC := Common.one_le_two_mul _ (Common.one_le_two_mul _ (factorial_positive (Γ := Γ) z.far))
  refine (Division.quo_mul_mul (x := d*inst2 z.signed.neg p (var 0))
    (Common.pos_of_one_le (carry_scale_positive z hZ)) (Common.pos_of_one_le hp)).eqSymm.eqTrans ?_
  refine .eqTrans (congrAp2 quoF ?_ ?_) (Division.quo_mul_mul
    (Common.pos_of_one_le hD) (Common.pos_of_one_le hC))
  · ipra_lc 𝔞 d*natEq hY
  · unfold scale TerminalOriginalPrimeLoss.denominator
    ipra_ring

theorem carry_at_level (d : PTm 1) (hZ : Γ ⊢[PRAAx] le one z.baseLogDen)
    (high : Γ ⊢[PRAAx] le z.far z.exceptionPrime) :
    Γ ⊢[PRAAx] carryCap z z.exceptionPrime d ≐ levelExponent z.lifts z.placeCount z.base d := by
  unfold carryCap
  apply Division.quo_eq_mul (Common.pos_of_one_le (carry_scale_positive z hZ))
  simp only [z.loss_at,at_variable]
  have hit := level_at z.twist z.far z.exceptionPrime z.lifts z.placeCount (z.near*z.base)
    z.base z.baseLogNum z.baseLogDen (small_zero_at_cutoff _ _ _ high)
  ipra_rw [hit]
  unfold scale TerminalOriginalPrimeLoss.level levelExponent
  ipra_ring

theorem carry_outside (p d : PTm 1) (hZ : Γ ⊢[PRAAx] le one z.baseLogDen)
    (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero)
    (other : Γ ⊢[PRAAx] neg (p ≐ z.exceptionPrime)) :
    Γ ⊢[PRAAx] carryCap z p d ≐ zero := by
  unfold carryCap
  apply Division.quo_eq_mul (Common.pos_of_one_le (carry_scale_positive z hZ))
  simp only [z.loss_at,at_variable]
  ipra_rw [zero_outside _ _ _ _ z.lifts z.placeCount (z.near*z.base)
    z.base z.baseLogNum z.baseLogDen off other]
  ipra_ring

#print axioms carry_at_ordinary
#print axioms carry_at_level
#print axioms carry_outside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
