import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexExact
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateVolumeScale

/-! The original ninefold loss bound pays the index of all
translates, at the cubic error scale. No extra rounding term is
needed even when the signed charge reaches its exact limit. -/

set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossScale

open_ipra
open LeanProofs.IPRA.Analysis.PolynomialBisection (zle_scale_cancel)
open TerminalIndexExact (paid)
open TerminalRateExactFees (ceil)

variable {Γ : List (Fm PTm 1)}

private theorem halves (a b : PTm 1) :
    ZT.toZ Γ ⟨a,b⟩ = Groth.ι (Q.mk Γ a) - Groth.ι (Q.mk Γ b) := rfl

theorem settle (D G T C S g a L F ℓ V : PTm 1) (A : ZT 1)
    (pos : Γ ⊢[PRAAx] le one (C*G))
    (hs : Γ ⊢[PRAAx] le one S) (hf : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] le (two*S*(F*F)*A.pos) (two*S*(F*F)*A.neg+num 9*C*T*V))
    (loss : Γ ⊢[PRAAx] le (F*num 9*V) (two*S*g*a*(L*L*L)*G))
    (read : Γ ⊢[PRAAx] D*g*a*(L*L*L) ≐ ℓ*(F*F*F)) :
    Γ ⊢[PRAAx] zle (ceil (ZT.ofNat D*A) (C*G)) (ZT.ofNat (T*ℓ)) := by
  refine paid _ _ _ pos ?_
  have hp : Γ ⊢[PRAAx] le one (two*S*(F*F)*F) := by ipra_pos [hs,hf]
  apply zle_scale_cancel hp
  have estimate : Γ ⊢[PRAAx] zle (ZT.ofNat (two*S*(F*F))*A) (ZT.ofNat (num 9*C*T*V)) := by
    cases A
    apply zle_of_comb (sl h) ?_ (nn_sl h)
    ipra_close [halves]
  ipra_zle 𝔞 (D*F)*zsl estimate + 𝔞 (D*C*T)*sl loss with -𝔞 (two*S*G*C*T)*natEq read

#print axioms settle

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexLossScale
