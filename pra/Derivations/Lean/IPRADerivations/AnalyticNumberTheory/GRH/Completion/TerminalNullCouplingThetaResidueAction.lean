import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnscaledIsogeny
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedAction
import IPRADerivations.Algebra.FiniteSeries.RescaledAction

/-! # The rescaled action only needs an inverse in the quotient

Write b for the actual coefficient and B for the chosen lift.
The higher terms acquire a factor of X^I. At the remaining degree
the projection takes J b to the image of J B, hence to the unit. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open HeckeColengthResidueSums (scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_scaled_endomorphism (q p D I R S U V P J B N b W : PTm n)
    (signed : Γ ⊢[PRAAx] signedAction q p D I R S U V P J B)
    (gap : Γ ⊢[PRAAx] jetVanish q D N W (I + succ I))
    (row : Γ ⊢[PRAAx] lt (succ I) N ⟶ scalarVector p I one b ≐ scalarVector p I one B) :
    Γ ⊢[PRAAx] projectJet p I N (scaledEndomorphism q D R S N J (succ I) b W) ≐
      jetMonomial p I N (succ I) (unit (monicPacket p I zero zero)) := by
  unfold signedAction at signed
  ipra_rcases signed as ⟨packet,_,_,norm,inv,_⟩
  have hom := packet_hom _ _ _ _ _ _ _ _ packet
  unfold parameterPacket at packet
  ipra_rcases packet as ⟨hp,hq,div,_,hi,dim,hR,_,root,_⟩
  have kill := MonicCoefficients.project_generator_power p q D I R S U hp hq div hi dim hR root
  exact project_scaled_endomorphism_at q p D I R S I zero zero (MonicBasis.basis q D one)
    J B N (succ I) b W (le_trans Common.one_le_two hp) hq (le_trans Common.one_le_two dim)
    hR hom kill norm inv gap row

#print axioms project_scaled_endomorphism

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
