import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeBalance

/-! Compute a single admissible signed exponent for the whole product. The quotient is rounded down once, after combining the jet, prime and exceptional-level terms. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GammaEulerMesh (factorial_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalAmountReserve (level error)
open TerminalCompletionNormHeight (completionHeightDifference)
open TerminalGainArchScaledJet (jet)
open TerminalGainCofinalSource (data)
open TerminalGainRounding (floor floor_bounds)
open TerminalGainWeight (column)
open TerminalJoinNearBound (charge loss)
open TerminalLongFormBudget (completionCost)
open TerminalOriginalGainTranspose (allUnits)
open TerminalRateClearing (denominator)
open TerminalRateDirection (periodAt)
open TerminalRateVolumeCancellation (comparison)
open TerminalRateVolumeReserve (retained)

variable {Γ : List (Fm PTm 1)}

def dividend (r D E S m a k c H P U : PTm 1) :=
  ZT.ofNat (D*r)*(ZT.ofNat (S*(m*c*H)+E*m*k*U)-ZT.ofNat (S*E*a*c*P))

def exponent (N b ℓ loss idx v r D E F S m a k c H P U : PTm 1) :=
  let room := two*(r*ℓ)+two*idx+completionCost N b ℓ r v+v*(ℓ+loss)
  ZT.ofNat (room+one)+floor (dividend r D E S m a k c H P U) (S*E*F)

private theorem halves (a b : PTm 1) :
    ZT.toZ Γ ⟨a,b⟩ = Groth.ι (Q.mk Γ a) - Groth.ι (Q.mk Γ b) := rfl

theorem rounded (N b ℓ loss idx v r D E F S m a k c H P U C K : PTm 1)
    (den : Γ ⊢[PRAAx] le one (S*E*F)) :
    let price := exponent N b ℓ loss idx v r D E F S m a k c H P U
    let goal := completionHeightDifference N b ℓ r v zero loss
      (two*(r*ℓ)+r*C*K) zero zero zero idx
    Γ ⊢[PRAAx] comparison price goal r (C*K) D E F S m a k c H P U := by
  intro price goal
  have h := (floor_bounds (dividend r D E S m a k c H P U) (S*E*F) den).andE₁
  unfold comparison
  refine zle_of_comb (zsl h) ?_ (nn_zsl h)
  ipra_close [price,goal,exponent,completionHeightDifference,dividend,halves]

variable (s : Inputs) (t B I M L r v τ : PTm 1)

def volume :=
  let x := cutoffCoordinate
  let p := TerminalGainArchCofinal.level s x t I
  let z := data s x t B p
  let E := levelPower (fullCount s.leftModulus x)
  let H := jet M L E (periodAt s x t I M L) (x*z.base)
  let U := allUnits z (column M L) z.far (var 0)
  exponent z.far z.base (level s x t B) (loss s x t B) (charge s x t B τ one)
    v r (denominator s x t B) E (fact L) (fact z.far) z.lifts (x*z.base) z.rank
    (totalPlaceCount x) H (logNum M (fact L) p) U

theorem comparison_at (hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus cutoffCoordinate)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let E := levelPower (fullCount s.leftModulus x)
    let H := jet M L E (periodAt s x t I M L) (x*z.base)
    let U := allUnits z (column M L) z.far (var 0)
    let goal := TerminalRateResidual.allowance s x t B r v τ one
    Γ ⊢[PRAAx] comparison (volume s t B I M L r v τ) goal r (retained s x t B)
      (denominator s x t B) E (fact L) (fact z.far) z.lifts (x*z.base) z.rank
      (totalPlaceCount x) H (logNum M (fact L) p) U := by
  intro x p z E H U goal
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_mul _ _ Common.one_le_two hf
  exact rounded z.far z.base (level s x t B) (loss s x t B) (charge s x t B τ one)
    v r (denominator s x t B) E (fact L) (fact z.far) z.lifts (x*z.base) z.rank
    (totalPlaceCount x) H (logNum M (fact L) p) U (TerminalRateClearing.common s x t)
    (TerminalRateCancellation.keep (TerminalGainScalarAmounts.errorUnit
      (PrimeRemainderCofinalNearScale.atNear s x t) (LeanProofs.IPRA.Foundations.SequenceComposition.length z.places)
      (totalPlaceCount x) x z.baseLogNum))
    (Common.one_le_mul _ _ (Common.one_le_mul _ _ (factorial_positive _) hE) (factorial_positive _))

#print axioms rounded
#print axioms comparison_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
