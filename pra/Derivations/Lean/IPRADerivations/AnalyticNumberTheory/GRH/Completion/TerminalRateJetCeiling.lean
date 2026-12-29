import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetDirect
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSampledWitness

/-! # Subtracting the sampled center from a powered jet price

The direct price and the sampled charge contain opposite center
terms. Four units pay the mesh errors and one more pays the
center approximation. The harmonic ceiling costs three integer
units, with one further unit for the final comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetDirect

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under harmonicCeiling harmonic_ceiling_power_le)
open LeanProofs.IPRA.IntOrder (zle_scale_cancel)
open TerminalRateCompensatedLift (sampleCharge)
open TerminalRateDiagramBalance (price)

variable {Γ : List (Fm PTm 1)}

theorem ceiling (U V M F E S f J cp cn k H G Q R r X : PTm 1) (c : ZT 1)
    (hf : Γ ⊢[PRAAx] le one F) (he : Γ ⊢[PRAAx] le one E)
    (hg : Γ ⊢[PRAAx] le one G) (hR : Γ ⊢[PRAAx] le one R)
    (hr : Γ ⊢[PRAAx] le one r) (rank : Γ ⊢[PRAAx] le k r)
    (mesh : Γ ⊢[PRAAx] le r M) (size : Γ ⊢[PRAAx] le S X)
    (count : Γ ⊢[PRAAx] le f X)
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*F)*c)
      (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn)+ZT.ofNat (F*G)))
    (direct : Γ ⊢[PRAAx] under U V (M*F) (price M F J E S f zero zero zero cp cn)) :
    let K := G*(num 64*R)
    let rounded := harmonicCeiling (pw U (H*k)) (pw V (H*k)) K K - sampleCharge E S G k H Q R c
    Γ ⊢[PRAAx] zle (ZT.ofNat F*(rounded+ZT.ofNat one+ZT.ofNat (H*E*G*Q)))
      (ZT.ofNat (K*H*k*J+F*(num 5*H*K*E*X+num 4))) := by
  intro K rounded
  have hm := le_trans hr mesh
  have hk : Γ ⊢[PRAAx] le one K :=
    Common.one_le_mul _ _ hg (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hR)
  have cap := harmonic_ceiling_power_le (H*k) (Common.one_le_mul _ _ hm hf) hk direct
  have bound : Γ ⊢[PRAAx] le ((two*E+one)*S+E*f) (num 4*E*X) := by
    ipra_le 3*𝔞 E*sl size + 𝔞 S*sl he + 𝔞 E*sl count
  have row := Common.mul_le_mul (le_trans rank mesh) bound
  have offset := Common.mul_le_mul rank size
  apply zle_scale_cancel (Common.one_le_mul _ _ hm hr)
  ipra_zle [rounded,K,price,sampleCharge] 𝔞 r*zsl cap + 𝔞 (M*H*E*k*S*num 64*R)*zsl center +
    𝔞 (r*F*K*H)*sl row + 𝔞 (M*F*K*H*E)*sl offset

#print axioms ceiling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateJetDirect
