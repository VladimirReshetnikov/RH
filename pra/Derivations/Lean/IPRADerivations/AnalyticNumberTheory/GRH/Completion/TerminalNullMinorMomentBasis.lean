import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentPosition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMonomialProduct

/-! When the sum of spaced exponents fits the width, the selected
word represents the single monomial at that sum in the lifted algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open HeckeColengthResidueUnitSearch (coordinateVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_basis (p F S H J c P Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] lt (bandIndex p J c P Q) F) :
    Γ ⊢[PRAAx] wordBasis p F S H Q (position p F J c P Q) ≐
      coordinateVector F (bandIndex p J c P Q) := by
  have fit := fits_of_total p F J c P Q h
  refine lifted_product_monomial wordBasisBody addressBody p F S H Q _ _ hp h ?_
  unfold monomialFactors
  ipra_enter [hs] with [fit] using [subst_pairT,subst_addressData,subst_position,subst_fits]
  exact (word_basis_at _ _ _).eqTrans (monomial_congr _ (position_digit _ _ _ _ _ _ _ fit hs))

#print axioms selected_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
