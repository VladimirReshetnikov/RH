import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramSurplus

/-! Cancel both the signed mean and the direction against the main
diagram price. The totient scales both sides of the comparison and
can be omitted from the reduced test. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainCredit

open_ipra
open FinalLevelTargetPower (levelPower)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor)
open TerminalSourceMeshPrice (check)
open TerminalSourceTarget (charge)

variable {Γ : List (Fm PTm 1)}

def divisor (F E m : PTm 1) := F*F*E*m

/-- H is the one excess jet at length a. U is the complete unit sum.
The extra term h can be zero or any certified part of the surplus. -/
def credit (F f E m a k c A P S H U h : PTm 1) :=
  ZT.ofNat (F*F*(S*(m*c*H+h)+E*m*k*U))-
    ZT.ofNat (F*F*S*E*a*c*P+S*E*f*a*pw A (num 3))

theorem reduced (F f m a k c A P Y W R O q u X T S Δ H U J d e h : PTm 1)
    (count : Γ ⊢[PRAAx] f ≐ c*q)
    (mean : Γ ⊢[PRAAx] W+u*X+f*T+d ≐ f*Y+u*T)
    (rows : Γ ⊢[PRAAx] m*(c*H+k*J)+two*c*m*a*d+e ≐ R+levelPower f*O)
    (gap : Γ ⊢[PRAAx] levelPower f*U+Δ ≐ S*J)
    (reserve : Γ ⊢[PRAAx] le h e) :
    let E := levelPower f
    Γ ⊢[PRAAx] zle (ZT.ofNat q*credit F f E m a k c A P S H U h)
      (TerminalRateDirectionCredit.credit F f E m a k c A P Y W R O q u X T S Δ) := by
  intro E
  dsimp only [E,credit,TerminalRateDirectionCredit.credit,levelPower] at rows gap ⊢
  ipra_zle 𝔞 (F*F*S*q)*sl reserve with
    𝔞 (F*F*S*two*m*a*c*q)*natEq mean + (𝔞 (F*F*S*two*m*a*u*X)-𝔞 (F*F*S*two*m*a*u*T))*natEq count -
      𝔞 (F*F*S*q)*natEq rows - 𝔞 (F*F*q*m*k)*natEq gap

theorem apply_credit (s : SourceData) (r D M L F E m q : PTm 1) (v t net old : ZT 1)
    (lower : Γ ⊢[PRAAx] zle (ZT.ofNat q*net) old)
    (paid : Γ ⊢[PRAAx] check s r D one (divisor F E m) M L v t net) :
    Γ ⊢[PRAAx] check s r D one (TerminalRateDirectionCredit.divisor F E m q) M L v t old := by
  dsimp only [check,target,divisor,TerminalRateDirectionCredit.divisor] at paid ⊢
  ipra_zle 𝔞 q*zsl paid + 𝔞 (D*two*r*factor s*charge s)*zsl lower

#print axioms reduced
#print axioms apply_credit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainCredit
