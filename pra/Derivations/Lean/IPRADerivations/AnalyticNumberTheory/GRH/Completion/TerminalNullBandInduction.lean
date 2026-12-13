import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandInitial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandAdvance

/-! Compute the selected product coefficient over the entire internal list. The induction formula contains no quantifier over sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem simultaneous_product (p F S H J c P T Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (steps : Γ ⊢[PRAAx] bandSteps p F S H J c P T Q) :
    Γ ⊢[PRAAx] bandInvariant p F S H J c P T Q := by
  ipra_induct_upto Q using [subst_bandInvariant]
  · exact band_initial _ _ _ _ _ _ _ _ hp hF
  · ipra_step [ih,hs] with [hp,steps] using [Fermat.subst_prime,subst_bandSteps,subst_bandInvariant]
    exact band_next _ _ _ _ _ _ _ _ _ hp ih (band_steps_at _ _ _ _ _ _ _ _ _ _ steps hs)

#print axioms simultaneous_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
