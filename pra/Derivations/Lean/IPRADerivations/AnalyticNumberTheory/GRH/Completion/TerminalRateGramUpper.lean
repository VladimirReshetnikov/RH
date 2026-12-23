import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCeilingReciprocal
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmCappedPower
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmSign
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountFees

/-! # Pay the Gram bound using one signed logarithm

Read the four ceiling factors in the reverse direction to bound the
logarithm of their reciprocal. A bound on the logarithm of the given
norm then yields an exact comparison with the powered Gram rate. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (bounded_embed_iff embed)
open RationalLogarithmRate (under power under_scaled under_ceiling_reciprocal
  under_scalar_power cross_le_of_under_nonpos)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)
open TerminalRateBudget (raw scale scale_positive target)
open TerminalRateCeiling (bottom top)
open TerminalRateExactFees (Arch)
open TerminalRateMargin (raised)
open TerminalRateProduct (total)

variable {Γ : List (Fm PTm 1)}

private theorem reciprocal_target (D v : PTm 1) (a : ZT 1) (hD : Γ ⊢[PRAAx] le one D) :
    let K := scale D v
    let T := target v a
    Γ ⊢[PRAAx] under (bottom K T) (top K T) D (-a) := by
  intro K T
  have hk := scale_positive D v hD
  refine under_scaled hk hD (under_ceiling_reciprocal K T hk) ?_
  ipra_zle [T,K,target,raw,raised,scale] 𝔞 (two*D)

theorem inverse_rates (H : Arch) (D v r : PTm 1) (hD : Γ ⊢[PRAAx] le one D) :
    let T := rates H D v
    Γ ⊢[PRAAx] under (T.denominator v r) (T.numerator v r) D
      (total (monus v r) (-H.covolume) (-H.short) (-H.gamma) (-H.volume)) := by
  let price := fun a => reciprocal_target D v a hD
  exact RationalLogarithmRate.product hD (RationalLogarithmRate.product hD (RationalLogarithmRate.product hD (price H.covolume)
    (power _ hD (price H.short))) (power _ hD (price H.gamma))) (price H.volume)

theorem powered_gram (H : Arch) (D v r m e g : PTm 1)
    (hD : Γ ⊢[PRAAx] le one D)
    (cap : Γ ⊢[PRAAx] under (zabs (numeratorOf g)) (denominatorOf g) D
      (ZT.ofNat e*total (monus v r) H.covolume H.short H.gamma H.volume)) :
    let T := rates H D v
    Γ ⊢[PRAAx] bounded (embed (scalarPower g m))
      (pw (T.numerator v r) (e*m)) (pw (T.denominator v r) (e*m)) := by
  intro T
  have bound := under_scalar_power m hD cap
  have rev := power (e*m) hD (inverse_rates H D v r hD)
  refine (bounded_embed_iff (scalarPower g m) _ rev.andE₁.andE₁).andE₂.impE ?_
  exact cross_le_of_under_nonpos hD bound rev (by ipra_zle [total] 0)

#print axioms inverse_rates
#print axioms powered_gram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
