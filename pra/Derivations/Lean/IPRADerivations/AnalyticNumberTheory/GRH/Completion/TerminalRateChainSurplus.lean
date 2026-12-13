import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateChainBalance

/-! The volume tests can ignore the diagram surplus. Any nonnegative amount of that surplus only increases the credit at this step. -/

set_option autoImplicit false
set_option maxHeartbeats 1040000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainBalance

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainPrice (target)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (factor)
open TerminalSourceMeshPrice (check)
open TerminalSourceTarget (charge)
open TerminalRateChainCredit (divisor credit)

variable {Γ : List (Fm PTm 1)}

theorem add_surplus (s : SourceData) (r D M L F f E m a k c A P S H U h : PTm 1)
    (v t : ZT 1)
    (pay : Γ ⊢[PRAAx] check s r D one (divisor F E m) M L v t (credit F f E m a k c A P S H U zero)) :
    Γ ⊢[PRAAx] check s r D one (divisor F E m) M L v t (credit F f E m a k c A P S H U h) := by
  dsimp only [check,target,credit] at pay ⊢
  ipra_zle zsl pay + 𝔞 (D*two*r*factor s*charge s*F*F*S*h)

theorem test_of_zero (s : Inputs) (t B D M L r h : PTm 1) (cost goal : ZT 1)
    (pay : Γ ⊢[PRAAx] test s t B D M L r cost goal zero) :
    Γ ⊢[PRAAx] test s t B D M L r cost goal h :=
  add_surplus _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h cost goal pay

#print axioms add_surplus
#print axioms test_of_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateChainBalance
