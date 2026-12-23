import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalPrimeExponent
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

/-! # The common prime threshold at the original determinant source

Use the original gain for one lift, the exact loss of the whole chain
and the original squared logarithm denominator. Only the test on the
price depends on the choices made for an individual stage. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (halfThreshold)
open TerminalGainPrice (at_variable)
open TerminalNullFrame (PrimeStage)
open TerminalNullFrame.LiftSubst.Theta (CurveBranch)
open TerminalOriginalPrimeGainSum (gainNumerator)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier ordinary_at)
open private chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable (z : SourceData) {Γ : List (Fm PTm 1)}

def singleGain (p : PTm 1) :=
  gainNumerator z.twist p z.modulus z.conductor z.places z.near z.far z.base one z.rank

def primeThreshold (p : PTm 1) :=
  halfThreshold z.lifts (z.baseLogDen*z.baseLogDen) (fact z.far) (z.singleGain p)
    (inst2 z.signed.neg p (var 0))

def halfLoss (p : PTm 1) :=
  two*z.placeCount*(z.near*z.base)*(z.baseLogNum*z.baseLogNum)*liftMultiplier z.lifts p

theorem cleared_loss (p : PTm 1) (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one) :
    Γ ⊢[PRAAx] p*inst2 z.signed.neg p (var 0) ≐ two*fact z.far*z.halfLoss p := by
  have guard := chosen_guards _ _ _ active
  simp only [z.loss_at,at_variable]
  refine (ordinary_at _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two guard.andE₁.andE₁)
    (le_of_lt guard.andE₂) active).eqTrans ?_
  unfold halfLoss
  ipra_ring

def primeStage (p : PTm 1) (branch : CurveBranch) (h j g marks t : PTm 1) : PrimeStage 1 :=
  ⟨branch,z.twist,p,z.modulus,z.conductor,z.places,z.near,z.far,z.base,z.rank,h,j,g,marks,t⟩

theorem price_threshold (p : PTm 1) (branch : CurveBranch) (h j g marks t V cost w : PTm 1)
    (W : ZT 1) (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (hq : Γ ⊢[PRAAx] le one z.modulus) (hd : Γ ⊢[PRAAx] dvd z.modulus z.conductor)
    (hL : Γ ⊢[PRAAx] le one z.lifts) (hH : Γ ⊢[PRAAx] le one z.baseLogDen) :
    let a := z.primeStage p branch h j g marks t
    (Γ ⊢[PRAAx] a.valid) →
    (Γ ⊢[PRAAx] a.earlyCovered z.lifts V) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (z.baseLogDen*z.baseLogDen)*a.price z.lifts V cost w W)
      (ZT.ofNat (z.halfLoss p))) →
    (Γ ⊢[PRAAx] zle (z.primeThreshold p) (W+a.lower cost w)) := by
  intro a ok early test
  exact a.threshold_le _ _ _ _ _ _ _ _ ok hq hd (le_of_lt (chosen_guards _ _ _ active).andE₂)
    hL (Common.one_le_mul _ _ hH hH) early (z.cleared_loss p active) test

#print axioms cleared_loss
#print axioms price_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
