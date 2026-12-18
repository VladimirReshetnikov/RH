import IPRADerivations.Core.AlgebraTactics
import IPRADerivations.Foundations.SignedWeightedRounding

/-! # Rounding a signed contribution at a common denominator

The two terms can have opposite signs. First combine their cleared
values. Only the second term has to be rounded. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA

open_ipra
open _root_.LeanProofs.IPRA.Foundations.SignedFloor (zceil zceil_bounds le_zfloor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Foundations.SignedFloor

theorem scaled_ceiling (K U F c : PTm n) (a R H : ZT n)
    (hc : Γ ⊢[PRAAx] le one c) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat (U*F*c)*a+ZT.ofNat (K*U)*R) (ZT.ofNat (K*c)*H)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (U*F)*(a+zceil (ZT.ofNat K*R) (c*F)-ZT.ofNat one))
      (ZT.ofNat K*H) := by
  have he := (zceil_bounds (ZT.ofNat K*R) (c*F) (Common.one_le_mul _ _ hc hF)).andE₂
  apply AlgebraTactics.zt_mul_le_cancel_nat_left hc
  ipra_zle zsl h + 𝔞 U*zsl he + sl (zero_le U)

#print axioms scaled_ceiling

end Foundations.SignedFloor

namespace AnalyticNumberTheory.GRH.TerminalRateExactFees

def ceil (a : ZT n) (d : PTm n) := zceil a d

theorem bounds (a : ZT n) (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat d*ceil a d) ⋏
      zle (ZT.ofNat d*ceil a d) (a+ZT.ofNat d) := by
  have h := zceil_bounds a d hd
  unfold ceil
  exact .andI h.andE₁ (by ipra_zle zsl h.andE₂ + sl (zero_le one))

#print axioms bounds

end AnalyticNumberTheory.GRH.TerminalRateExactFees

namespace AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open TerminalGainRounding (floor)
open TerminalRateExactFees (ceil bounds)

theorem le_floor (b a : ZT n) (D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat D*b) a) :
    Γ ⊢[PRAAx] zle b (floor a D) :=
  le_zfloor b a D hd h

theorem before_rounding (S E F room : PTm n) (X W a : ZT n)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one (S*E*F))
    (bound : Γ ⊢[PRAAx] zle (ZT.ofNat (S*E)*(ZT.ofNat F*(a-ZT.ofNat room)+W)) X) :
    Γ ⊢[PRAAx] zle a (ZT.ofNat (room+one)+floor X (S*E*F)-ceil W (one*F)) := by
  let δ := ceil W (one*F)
  have cost := (bounds W (one*F) (Common.one_le_mul _ _ (le_refl one) hF)).andE₂
  have raw : Γ ⊢[PRAAx] zle (ZT.ofNat (S*E*F)*(a+δ-ZT.ofNat (room+one))) X := by
    unfold δ
    ipra_zle zsl bound + 𝔞 (S*E)*zsl cost
  ipra_zle zsl (le_floor _ X _ hD raw)

#print axioms le_floor
#print axioms before_rounding

end AnalyticNumberTheory.GRH.TerminalDeterminantProduct
end LeanProofs.IPRA
