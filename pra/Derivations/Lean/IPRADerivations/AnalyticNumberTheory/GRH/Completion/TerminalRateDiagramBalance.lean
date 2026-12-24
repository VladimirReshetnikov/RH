import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmPowerReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicColumn

/-! # The price of replacing a short column by a compensated quotient

The number of factorials and the positive level exponent are each
bounded by the total box allowance. The total number of boxes may
grow by the precision multiplier r, which is paid by both the mesh
and the signed center comparison. The negative level exponent incurs
no rounding charge. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramBalance

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_cancel_power)
open TerminalRateCyclicSourceCap (residual)

variable {Γ : List (Fm PTm 1)}

def price (M F R E S n h d P cp cn : PTm 1) :=
  ZT.ofNat M*(ZT.ofNat (R+E*h*P)-ZT.ofNat (E*d*P)-
    ZT.ofNat (E*S)*(ZT.ofNat (F+cp)-ZT.ofNat cn))+
    ZT.ofNat (F*((two*E+one)*S+E*n+E*h))

def charge (E S G O X : PTm 1) (C : ZT 1) :=
  ZT.ofNat E*(ZT.ofNat S*(ZT.ofNat G+C)+ZT.ofNat (G*(O+X)))

def corrected (u v U Y E S G O X : PTm 1) (C : ZT 1) :=
  under (pw u E*Y) (pw v E*U) G (charge E S G O X C)

private theorem balance (M F R E S n h d P cp cn r G O X f a A : PTm 1) (C : ZT 1)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (mesh : Γ ⊢[PRAAx] le r M) (logs : Γ ⊢[PRAAx] le F A)
    (lengths : Γ ⊢[PRAAx] le S (r*f*a)) (count : Γ ⊢[PRAAx] le n (f*a))
    (level : Γ ⊢[PRAAx] le h (f*a))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*F)*C)
      (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn)+ZT.ofNat (F*G))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (M*F)*charge E S G O X C+
      ZT.ofNat G*price M F R E S n h d P cp cn)
      (ZT.ofNat (M*G)*residual R E (F*O+h*P) (E*d*P) f a A F X) := by
  have terms : Γ ⊢[PRAAx] le ((two*E+one)*S+E*n+E*h) (num 5*E*f*a*M) := by
    have hs := le_trans lengths (mul_le_mul_right a (mul_le_mul_right f mesh))
    ipra_le 3*𝔞 E*sl hs + 𝔞 S*sl he + 𝔞 E*sl count + 𝔞 E*sl level +
      2*𝔞 (E*f*a)*sl (le_trans hr mesh)
  apply zle_scale_cancel hr
  unfold price charge TerminalRateCyclicSourceCap.residual
  refine zle_of_comb (𝔞 (r*G*F)*sl terms + 𝔞 (M*E*S)*zsl center +
    𝔞 (M*G*F*E)*sl lengths + 6*𝔞 (M*G*E*r*f*a)*sl logs) ?_ (by znn)
  ipra_norm [two,sl_def,zsl_def]
  ring

theorem under_of_corrected (u v U Y M F R E S n h d P cp cn r G O X f a A : PTm 1) (C : ZT 1)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (hf : Γ ⊢[PRAAx] le one F) (hg : Γ ⊢[PRAAx] le one G)
    (mesh : Γ ⊢[PRAAx] le r M) (logs : Γ ⊢[PRAAx] le F A)
    (lengths : Γ ⊢[PRAAx] le S (r*f*a)) (count : Γ ⊢[PRAAx] le n (f*a))
    (level : Γ ⊢[PRAAx] le h (f*a))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*F)*C)
      (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn)+ZT.ofNat (F*G)))
    (paid : Γ ⊢[PRAAx] under U Y (M*F) (price M F R E S n h d P cp cn))
    (cap : Γ ⊢[PRAAx] corrected u v U Y E S G O X C) :
    Γ ⊢[PRAAx] under u v (E*F) (residual R E (F*O+h*P) (E*d*P) f a A F X) := by
  have fit := balance M F R E S n h d P cp cn r G O X f a A C he hr mesh logs lengths count level center
  refine under_cancel_power E he hg (Common.one_le_mul _ _ (le_trans hr mesh) hf)
    (Common.one_le_mul _ _ he hf) cap paid ?_
  ipra_zle 𝔞 (E*F)*zsl fit

#print axioms under_of_corrected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramBalance
