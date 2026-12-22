import IPRADerivations.Algebra.FiniteSeries.NegativePowerLabels
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainPartnerUnit

/-! # The routed site has the exact label used by the prime gain -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_pow_left)
open ReducedResidues (label forwardTable forward_label_of_opposite)
open TerminalOriginalPrimeGain (partner)
open TerminalGainPartnerUnit (partner_readback opposite)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem forward_partner (p D E r a s : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (ha : Γ ⊢[PRAAx] lt a r) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    let t := entry (entry (forwardTable p D E r) a) s
    Γ ⊢[PRAAx] lt t (phi D) ⋏ label D t ≐ partner D p (entry E a) (label D s) := by
  intro t
  rw [partner,partner_readback]
  exact forward_label_of_opposite p D E r a s _ hD cop ha hs
    (opposite D _ hD (coprime_pow_left cop (entry E a)))

#print axioms forward_partner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
