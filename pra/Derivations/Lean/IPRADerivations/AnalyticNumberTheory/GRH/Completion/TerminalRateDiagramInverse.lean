import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramInversePrice

/-! # A lower price for the short column at the same center

The reverse weighted estimate costs four integer units. The short
column reserve covers these and the center terms cancel. Four units
per place and unit of length cover the two harmonic endpoint charges,
the center error and the change of the π sample. -/

set_option autoImplicit false
set_option maxHeartbeats 4590000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramBalance

open_ipra

open LeanProofs.IPRA.IntOrder (zle_scale_cancel)
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_cancel_power)
open TerminalRateDiagramPrice (inversePrice)

variable {Γ : List (Fm PTm 1)}

def inverseColumn (F Z E h d P W : PTm 1) :=
  ZT.ofNat (E*d*P+num 4*E*F*W)-ZT.ofNat (Z+E*h*P)

private theorem inverse_balance (M F R E S h d P cp cn r G O X W Z : PTm 1) (C : ZT 1)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (hg : Γ ⊢[PRAAx] le one G) (hx : Γ ⊢[PRAAx] le (num 4) X)
    (mesh : Γ ⊢[PRAAx] le r M) (lengths : Γ ⊢[PRAAx] le S (r*W))
    (slots : Γ ⊢[PRAAx] le d W) (lower : Γ ⊢[PRAAx] le Z R)
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn))
      (ZT.ofNat (r*F)*C+ZT.ofNat (F*G))) :
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (M*F)*(ZT.ofNat (num 4)-charge E S G O X C)+
        ZT.ofNat G*inversePrice M F R E S h d P cp cn W)
      (ZT.ofNat (M*G)*inverseColumn F Z E h d P W) := by
  have room : Γ ⊢[PRAAx] le (num 4) (E*G*(O+X)) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul
      (Common.one_le_mul _ _ he hg) (le_trans hx (le_add_left _ _)))
  have errors : Γ ⊢[PRAAx] le (S+d) (two*M*W) := by
    ipra_le sl lengths + 𝔞 W*sl mesh + sl slots + 𝔞 W*sl (le_trans hr mesh)
  apply zle_scale_cancel hr
  ipra_zle [inverseColumn,charge,inversePrice]
    𝔞 (r*M*F)*sl room + 𝔞 (r*M*G)*sl lower + 𝔞 (M*E*S)*zsl center +
    𝔞 (M*E*F*G)*sl lengths + 𝔞 (r*E*F*G)*sl errors

theorem under_inverse (u v U Y M F R E S h d P cp cn r G O X W Z : PTm 1) (C : ZT 1)
    (he : Γ ⊢[PRAAx] le one E) (hr : Γ ⊢[PRAAx] le one r)
    (hf : Γ ⊢[PRAAx] le one F) (hg : Γ ⊢[PRAAx] le one G)
    (hx : Γ ⊢[PRAAx] le (num 4) X) (mesh : Γ ⊢[PRAAx] le r M)
    (lengths : Γ ⊢[PRAAx] le S (r*W)) (slots : Γ ⊢[PRAAx] le d W)
    (lower : Γ ⊢[PRAAx] le Z R)
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn))
      (ZT.ofNat (r*F)*C+ZT.ofNat (F*G)))
    (paid : Γ ⊢[PRAAx] under Y U (M*F) (inversePrice M F R E S h d P cp cn W))
    (cap : Γ ⊢[PRAAx] under (pw v E*U) (pw u E*Y) G (ZT.ofNat (num 4)-charge E S G O X C)) :
    Γ ⊢[PRAAx] under v u (E*F) (inverseColumn F Z E h d P W) := by
  have fit := inverse_balance M F R E S h d P cp cn r G O X W Z C he hr hg hx mesh lengths slots
    lower center
  refine under_cancel_power E he hg (Common.one_le_mul _ _ (le_trans hr mesh) hf)
    (Common.one_le_mul _ _ he hf) cap paid ?_
  ipra_zle 𝔞 (E*F)*zsl fit

#print axioms under_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateDiagramBalance
