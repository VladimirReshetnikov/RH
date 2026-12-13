import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantRoomPower

/-! Cancel the short jets against the long volume using the actual gap
identity. The unit sum has already left the residual W, so it reappears
on the measured side of the original, unadjusted comparison. No signed
division by the far factorial is used. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLocalHeight (Budget)
open TerminalLongFormBudget (rankFactor completionCost completion_budget)
open TerminalRateVolumeCancellation (tests)

variable {Γ : List (Fm PTm 1)}

def measured (D F S P₀ r m k units u : PTm 1) (b : Budget) (arch W : ZT 1) :=
  zle (ZT.ofNat (S*P₀*F)*arch+ZT.ofNat D*(W+ZT.ofNat (P₀*r*m*k*units)))
    (ZT.ofNat (S*P₀*F)*b.total u)

theorem measured_of_split (D F S P₀ r m k units u : PTm 1) (b : Budget) (arch W : ZT 1)
    (fit : Γ ⊢[PRAAx] b.fits)
    (cost : Γ ⊢[PRAAx] zle arch (b.arch u))
    (fee : Γ ⊢[PRAAx] zle (ZT.ofNat D*(W+ZT.ofNat (P₀*r*m*k*units)))
      (ZT.ofNat (S*P₀*F)*b.finite u)) :
    Γ ⊢[PRAAx] measured D F S P₀ r m k units u b arch W := by
  unfold measured
  ipra_zle 𝔞 (S*P₀*F)*zsl cost + zsl fee + 𝔞 (S*P₀*F)*zsl (b.split u fit)

theorem original_of_rates (b : Budget) (u r v N base ℓ U idx D E F S m a k c H J p Δ units P₀ : PTm 1)
    (arch W : ZT 1)
    (rv : Γ ⊢[PRAAx] le r v)
    (fit : Γ ⊢[PRAAx] le (rankFactor N base*v) ((rankFactor N base+one)*r))
    (count : Γ ⊢[PRAAx] le idx (num 3*v*U))
    (gap : Γ ⊢[PRAAx] E*units+Δ ≐ S*J)
    (rates : Γ ⊢[PRAAx] tests b u r v N base ℓ U idx D E F S m a k c H J p Δ)
    (pay : Γ ⊢[PRAAx] measured D F S P₀ r m k units u b arch W) :
    Γ ⊢[PRAAx] originalNet E F D m c H a p (S*P₀) r v ℓ U arch W := by
  unfold tests at rates
  ipra_rcases rates as ⟨cov,vol,index,aux⟩
  have paid := completion_budget N base ℓ r v rv fit
  unfold measured Budget.total at pay
  unfold originalNet perCopy
  ipra_zle 𝔞 E*zsl pay + 𝔞 (S*P₀)*zsl cov + 𝔞 P₀*zsl vol +
    𝔞 (S*P₀*E*F*two)*(zsl index + sl count) + 𝔞 (S*P₀*E*F)*(zsl aux + sl paid) +
    𝔞 (D*P₀*m*k*Δ)*sl rv with 𝔞 (D*P₀*r*m*k)*natEq gap

#print axioms measured_of_split
#print axioms original_of_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
