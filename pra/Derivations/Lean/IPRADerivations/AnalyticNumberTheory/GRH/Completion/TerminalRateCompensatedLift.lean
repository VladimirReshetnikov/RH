import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalWeightedCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeActualRank

/-! # Remove the rational jet factor from a bound for the lifts

Keep the power of the rational factor in the estimate for the product.
The reciprocal jet bound cancels it. Of the 109 units in the real
estimate, 108 are available to the source and one covers both the
harmonic ceiling and the mesh error. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift

open_ipra
open LeanProofs.IPRA.Analysis
open PolynomialBisection (zle_scale_cancel)
open RationalLogarithmRate (under harmonicCeiling weighted_ceiling)
open TerminalRateJetReciprocal (jetPrice)

variable {Γ : List (Fm PTm 1)}

def allowance (X E F S cp cn k H γ W : PTm 1) :=
  ZT.ofNat H*(ZT.ofNat (num 108*W+num 192*k*γ)-
    ZT.ofNat (num 64*X*k*E*S)*(ZT.ofNat (F+cp)-ZT.ofNat cn))

def compensated (A B U V X E F S cp cn k H γ W : PTm 1) :=
  under (pw A E*pw U (H*k)) (pw B E*pw V (H*k)) (num 64*X*F)
    (allowance X E F S cp cn k H γ W)

theorem cancel_charge (A B D P X E M F S cp cn k d v γ W J : PTm 1)
    (ht : Γ ⊢[PRAAx] le one (M*F))
    (pad : Γ ⊢[PRAAx] le (num 384*(X*E*F)) (D*(d*v)*W))
    (mesh : Γ ⊢[PRAAx] le (num 128*(X*E*F)*k*S) (M*W))
    (h : Γ ⊢[PRAAx] zle
      (ZT.ofNat (num 64*X*F*(M*F)*E)*(harmonicCeiling A B D D-ZT.ofNat (num 3)))
      (ZT.ofNat D*(ZT.ofNat (M*F)*allowance X E F S cp cn k (d*v) γ W+
        ZT.ofNat (num 64*X*F*(d*v*k))*jetPrice M F E cp cn S J))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64*(X*E*F)*P)*harmonicCeiling A B D D)
      (ZT.ofNat (D*(d*P)*v)*(ZT.ofNat (num 109*W+num 192*k*γ)-ZT.ofNat (num 64*k*(X*J)))) := by
  apply zle_scale_cancel (Common.one_le_two_mul _ ht)
  ipra_zle [allowance,jetPrice] 2*𝔞 P*zsl h + 𝔞 (M*F*P)*sl pad + 𝔞 (F*D*P*d*v)*sl mesh

theorem cancel (A B U V D P X E M F S cp cn k d v γ W J : PTm 1)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] le one D) (hx : Γ ⊢[PRAAx] le one X)
    (hm : Γ ⊢[PRAAx] le one M) (hf : Γ ⊢[PRAAx] le one F)
    (pad : Γ ⊢[PRAAx] le (num 384*(X*E*F)) (D*(d*v)*W))
    (mesh : Γ ⊢[PRAAx] le (num 128*(X*E*F)*k*S) (M*W))
    (inv : Γ ⊢[PRAAx] under V U (M*F) (jetPrice M F E cp cn S J))
    (cap : Γ ⊢[PRAAx] compensated A B U V X E F S cp cn k (d*v) γ W) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (num 64*(X*E*F)*P)*harmonicCeiling A B D D)
      (ZT.ofNat (D*(d*P)*v)*(ZT.ofNat (num 109*W+num 192*k*γ)-ZT.ofNat (num 64*k*(X*J)))) := by
  have hn := Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hx) hf
  have ht := Common.one_le_mul _ _ hm hf
  have h := weighted_ceiling E (d*v*k) hd hn ht ha hb cap inv
  exact cancel_charge A B D P X E M F S cp cn k d v γ W J ht pad mesh h

#print axioms cancel_charge
#print axioms cancel

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCompensatedLift
