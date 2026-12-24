import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold
import IPRADerivations.Foundations.SignedCeilings

/-! # Comparing rounded charges at different scales

When the loss per unit of scale increases, the signed threshold
decreases. The unsigned allowance for copies of the same loss
increases, even when the copy count also changes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (zceil_le_zceil_of_mul_le_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H K Y Z : PTm n}

/-- Compare the two ceilings directly, with no assumption on the sign
of either net gain. -/
theorem halfThreshold_antitone (L F G : PTm n)
    (hl : Γ ⊢[PRAAx] le one L) (hf : Γ ⊢[PRAAx] le one F)
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (loss : Γ ⊢[PRAAx] le (H*Z) (K*Y)) :
    Γ ⊢[PRAAx] zle (halfThreshold L H F G Y) (halfThreshold L K F G Z) := by
  unfold halfThreshold
  apply zceil_le_zceil_of_mul_le_mul (by ipra_pos) (by ipra_pos)
  ipra_zle 𝔞 (two*L*(two*F))*sl loss

/-- At fixed multiplier P, compare floors after multiplying by the
respective copy counts. -/
theorem loss_allowance_mono (P F : PTm n) {U V : PTm n}
    (hf : Γ ⊢[PRAAx] le one F) (hh : Γ ⊢[PRAAx] le one H)
    (hk : Γ ⊢[PRAAx] le one K) (count : Γ ⊢[PRAAx] le U V)
    (loss : Γ ⊢[PRAAx] le (H*Z) (K*Y)) :
    Γ ⊢[PRAAx] le (quo (P*U*Z) (F*K)) (quo (P*V*Y) (F*H)) := by
  have den := Common.one_le_mul F K hf hk
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le (Common.one_le_mul F H hf hh))
  apply Common.mul_cancel_le den
  have pay := Division.mul_quo_le (x := P*U*Z) (Common.pos_of_one_le den)
  ipra_le 𝔞 (F*H)*sl pay + 𝔞 (F*P*U)*sl loss + 𝔞 (F*P*K*Y)*sl count

#print axioms halfThreshold_antitone
#print axioms loss_allowance_mono

end LeanProofs.IPRA.Analysis.GradedExponential
