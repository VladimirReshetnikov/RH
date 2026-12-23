import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.Header

/-! # Paying for a rounded root and a family of rounded entries

At denominator D allow 2D+6 extra units for two rounded logarithms per copy.
The same reserve covers three units per entry in each of v rows. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Foundations.SignedRounding

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rounding_reserve (D T e P v k W : PTm n) (a b C H : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] le one v)
    (room : Γ ⊢[PRAAx] le (T*(num 8+num 3*k)) W)
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat e*a) (b+ZT.ofNat (e*(two*D+num 6))))
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat (T*P)*b+C) (ZT.ofNat (D*(e*P))*H)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (T*(e*P))*a+C+ZT.ofNat (num 3*T*(e*P)*v*k))
      (ZT.ofNat (D*(e*P))*(H+ZT.ofNat (v*W))) := by
  have fit : Γ ⊢[PRAAx] le (T*(two*D+num 6)+num 3*T*v*k) (D*v*W) := by
    ipra_le 𝔞 (D*v)*sl room + 𝔞 (T*(two*D+num 6))*sl hv +
      𝔞 (num 3*T*v*(two+k))*sl hd
  ipra_zle 𝔞 (T*P)*zsl cost + zsl paid + 𝔞 (e*P)*sl fit

#print axioms rounding_reserve

end LeanProofs.IPRA.Foundations.SignedRounding
