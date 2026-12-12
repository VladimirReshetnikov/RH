import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeCancellation

/-! Pay the jet error, the two prime rounding charges and the loss
at one ninth scale out of eleven cubic units per selected column.
The final four numerator units cover the two ceiling comparisons and
the padding in the observed covolume. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5900

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeFees

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open PrimeRemainderHarmonicBound (logNum)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateChainCredit (credit divisor)
open TerminalRateVolumeCancellation (comparison)
open TerminalSourceMeshPrice (check)

variable {Γ : List (Fm PTm 1)}

private theorem pay (r ℓ D K F f g a Z L A R : PTm 1)
    (reserve : Γ ⊢[PRAAx] le (num 11*r*ℓ+num 4) (r*K))
    (jet : Γ ⊢[PRAAx] le (D*f*a*A) (num 8*ℓ*(F*F*F)))
    (round : Γ ⊢[PRAAx] le (D*R) (ℓ*F))
    (loss : Γ ⊢[PRAAx] le (D*g*a*(L*L*L)) (ℓ*(Z*Z*Z))) :
    Γ ⊢[PRAAx] le
      ((num 9*Z*Z*Z)*(F*F*F)*num 4+D*r*((num 9*Z*Z*Z)*(f*a*A+two*F*F*R)+two*(F*F*F)*g*a*(L*L*L)))
      ((num 9*Z*Z*Z)*(F*F*F)*(r*K)) := by
  have budget := mul_le_mul_left (num 9*Z*Z*Z*(F*F*F)) reserve
  have e := mul_le_mul_left (r*(num 9*Z*Z*Z)) jet
  have t := mul_le_mul_left (two*r*(num 9*Z*Z*Z)*F*F) round
  have l := mul_le_mul_left (two*r*(F*F*F)) loss
  ipra_le! with [budget,e,t,l]

theorem settle (s : SourceData) (r ℓ D K E M L f c H U : PTm 1) (cost t : ZT 1) :
    let F := fact L
    let S := fact s.far
    let Z := s.baseLogDen
    let m := s.lifts
    let a := s.near*s.base
    let k := s.rank
    let P := logNum M F s.exceptionPrime
    let A := logNum M F s.base
    let g := credit F f E m a k c A P S H U zero
    (Γ ⊢[PRAAx] comparison cost t r K D E F S m a k c H P U) →
    (Γ ⊢[PRAAx] le (num 11*r*ℓ+num 4) (r*K)) →
    (Γ ⊢[PRAAx] le (D*f*a*pw A (num 3)) (num 8*ℓ*(F*F*F))) →
    (Γ ⊢[PRAAx] le (D*(s.far*(s.far*F)+P)) (ℓ*F)) →
    (Γ ⊢[PRAAx] le (D*s.placeCount*a*(s.baseLogNum*s.baseLogNum*s.baseLogNum)) (ℓ*(Z*Z*Z))) →
    (Γ ⊢[PRAAx] check s r D one (divisor F E m) M L cost t g) := by
  intro F S Z m a k P A g paid reserve jet round loss
  have charge := pay r ℓ D K F f s.placeCount a Z s.baseLogNum (pw A (num 3))
    (s.far*(s.far*F)+P) reserve jet round loss
  dsimp only [g,comparison,credit,divisor,check,target,TerminalSourceCredit.factor,
    TerminalSourceCredit.lossBound,TerminalSourceTarget.charge,TerminalSourceGain.scale,
    TerminalOriginalPrimeLoss.denominator,TerminalSourceBudget.rounding,F,S,Z,m,a,k,P,A] at paid charge ⊢
  ipra_zle 𝔞 (two*F*F*m*(num 9*Z*Z*Z))*zsl paid + 𝔞 (two*S*E*m)*sl charge

#print axioms settle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateVolumeFees
