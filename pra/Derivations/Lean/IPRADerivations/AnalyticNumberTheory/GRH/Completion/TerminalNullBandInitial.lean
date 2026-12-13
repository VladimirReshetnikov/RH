import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandRule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandUnit

/-! The empty product has coefficient one at the initial address, with support in the first block. -/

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
open HeckeColengthResidueAlgebra (product_fold_zero product_fold_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem band_initial (p F S H J c P T : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] bandInvariant p F S H J c P T zero := by
  let q := pw p (succ H)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp.andE₁ (le_base_pw (Common.one_le_succ _))
  have hw := pw_one_le (le_trans Common.one_le_two hp.andE₁) (siteShift J c zero)
  have e : Γ ⊢[PRAAx] bandProduct p F S H T zero ≐ coordinateVector F zero :=
    (product_fold_zero bandEntry _ _ _ _ T).eqTrans (lift_unit_monomial p F S H hp hF)
  dsimp only [bandInvariant,bandReady,bandIndex,bandScalar]
  ipra_rw [e,sum_zero,prod_zero] using [subst_withinBand,subst_entry]
  refine .andI (.andI hw (basis_prefix _ _ _ hq hw)) ?_
  have reduce := (div_mod_unique_at (Common.pos_of_one_le (le_trans Common.one_le_two hq))
    (show Γ ⊢[PRAAx] one ≐ q*zero+one by ipra_ring) (show Γ ⊢[PRAAx] lt one q from hq)).andE₂
  exact (coordinate_vector_at _ _ _ hF).eqTrans ((eqb_of_eq (.eqRefl _)).eqTrans reduce.eqSymm)

#print axioms band_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
