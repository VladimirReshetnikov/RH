import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCompensatedLift

/-! # Use the lift estimate at a later pair of samples

The center may have a new denominator G. The price for the reciprocal
jet factor may apply only to its p-th power. If the center error is at
most 1/r and p ≥ r, one unit of the allowance pays for both changes.
The original estimate for the harmonic ceiling then applies. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_scale_cancel)
open RationalLogarithmRate (under harmonicCeiling weighted_ceiling_power)
open TerminalRateJetReciprocal (jetPrice)

variable {Γ : List (Fm PTm 1)}

def sampleAllowance (X E F S G k H γ W : PTm 1) (c : ZT 1) :=
  ZT.ofNat H*(ZT.ofNat (G*(num 107*W+num 192*k*γ))-
    ZT.ofNat (num 64*X*k*E*S*F)*(ZT.ofNat G+c))

def sampled (A B U V X E F S G k H γ W : PTm 1) (c : ZT 1) :=
  under (pw A E*pw U (H*k)) (pw B E*pw V (H*k)) (G*(num 64*X*F))
    (sampleAllowance X E F S G k H γ W c)

private theorem absorb_samples (X E F S G k H γ W cp cn p r T : PTm 1) (c j : ZT 1)
    (hr : Γ ⊢[PRAAx] le one r) (hp : Γ ⊢[PRAAx] le r p)
    (room : Γ ⊢[PRAAx] le (num 128*(X*E*F)*k*S) (r*W))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn))
      (ZT.ofNat (r*F)*c+ZT.ofNat (F*G))) :
    let N := num 64*X*F
    Γ ⊢[PRAAx] zle
      (ZT.ofNat (T*p)*sampleAllowance X E F S G k H γ W c+
        ZT.ofNat (G*N*(H*k))*(ZT.ofNat p*j+ZT.ofNat (E*S)*ZT.ofNat T))
      (ZT.ofNat (G*p)*(ZT.ofNat T*allowance X E F S cp cn k H γ W+ZT.ofNat (N*(H*k))*j)) := by
  intro N
  apply zle_scale_cancel hr
  ipra_zle [sampleAllowance,allowance,N]
    64*𝔞 (T*H*p*X*k*E*S)*zsl center + 𝔞 (T*H*p*G)*sl room +
    64*𝔞 (T*H*G*X*F*k*E*S)*sl hp

theorem cancel_sampled (A B U V D P X E M F S cp cn k d v γ W J G p r : PTm 1) (c : ZT 1)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one X)
    (hf : Γ ⊢[PRAAx] le one F) (hg : Γ ⊢[PRAAx] le one G)
    (hr : Γ ⊢[PRAAx] le one r) (hp : Γ ⊢[PRAAx] le r p) (hm : Γ ⊢[PRAAx] le r M)
    (pad : Γ ⊢[PRAAx] le (num 384*(X*E*F)) (D*(d*v)*W))
    (room : Γ ⊢[PRAAx] le (num 128*(X*E*F)*k*S) (r*W))
    (center : Γ ⊢[PRAAx] zle (ZT.ofNat (r*G)*(ZT.ofNat cp-ZT.ofNat cn))
      (ZT.ofNat (r*F)*c+ZT.ofNat (F*G)))
    (inv : Γ ⊢[PRAAx] under (pw V p) (pw U p) (M*F)
      (ZT.ofNat p*jetPrice M F E cp cn S J+ZT.ofNat (E*S)*ZT.ofNat (M*F)))
    (cap : Γ ⊢[PRAAx] sampled A B U V X E F S G k (d*v) γ W c) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64*(X*E*F)*P)*harmonicCeiling A B D D)
      (ZT.ofNat (D*(d*P)*v)*(ZT.ofNat (num 109*W+num 192*k*γ)-ZT.ofNat (num 64*k*(X*J)))) := by
  have hn := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hx) hf
  have ht := Common.one_le_mul _ _ (le_trans hr hm) hf
  have h := weighted_ceiling_power E (d*v*k) p hd (Common.one_le_mul _ _ hg hn) ht ha hb cap inv
  have fit := absorb_samples X E F S G k (d*v) γ W cp cn p r (M*F) c (jetPrice M F E cp cn S J)
    hr hp room center
  refine cancel_charge A B D P X E M F S cp cn k d v γ W J ht pad
    (le_trans room (mul_le_mul_right W hm)) ?_
  apply zle_scale_cancel (Common.one_le_mul _ _ hg (le_trans hr hp))
  ipra_zle zsl h + 𝔞 D*zsl fit

#print axioms cancel_sampled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift
