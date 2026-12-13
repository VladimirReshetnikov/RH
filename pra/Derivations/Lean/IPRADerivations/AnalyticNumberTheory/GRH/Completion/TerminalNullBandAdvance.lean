import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandRule

/-! Update the product and the selected coefficient by one site without expanding any of the other coordinates. -/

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

theorem band_next (p F S H J c P T s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (prev : Γ ⊢[PRAAx] bandInvariant p F S H J c P T s)
    (step : Γ ⊢[PRAAx] bandAdvance p F S H J c P T s) :
    Γ ⊢[PRAAx] bandInvariant p F S H J c P T (succ s) := by
  have next := step.impE prev.andE₁
  have pos := Common.pos_of_one_le (pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H))
  dsimp only [bandInvariant,bandReady]
  ipra_rw [band_product_succ,band_index_succ,band_scalar_succ] using [subst_entry,subst_withinBand]
  refine .andI (.andI next.andE₁ next.andE₂.andE₁) ?_
  exact next.andE₂.andE₂.eqTrans (rem_mul_congr pos (.eqRefl _)
    ((congrAp2 remF prev.andE₂ (.eqRefl _)).eqTrans (rem_rem' _ pos)))

#print axioms band_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
