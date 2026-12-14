import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnscaledIsogeny
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedAction
import IPRADerivations.Algebra.FiniteSeries.OffsetRescaleCoefficient
import IPRADerivations.Algebra.FiniteSeries.MapLeadingUnit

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
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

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
  ipra_rcases packet as ⟨hp,hq,div,lo,hi,dim,hR,low,root,_⟩
  have expansion := rescaled_tail_coefficient q D R S N (MonicBasis.basis q D one) J
    (succ I) I b W hq (le_trans Common.one_le_two dim) hR norm gap
  refine (project_kernel_jet _ _ _ _ _ _ _ _ _ _ _ hp hq div lo hi dim hR low root expansion).eqTrans ?_
  refine jet_map_leading_unit projectBody q D R S p I zero zero (pairT p I) N (succ I) J B b hom inv ?_
  exact .impI ((project_body _ _ _).eqTrans ((row.wk.impE .hyp0).eqTrans (project_body _ _ _).eqSymm))

#print axioms project_scaled_endomorphism

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
