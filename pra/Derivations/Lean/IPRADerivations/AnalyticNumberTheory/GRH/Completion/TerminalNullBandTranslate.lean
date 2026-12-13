import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandShift

/-! Multiplication by a basis power translates the prefix into the corresponding block when the block fits below the monic relation. -/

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

theorem lift_band (p F S H W A b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (fit : Γ ⊢[PRAAx] le (b+W) F) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] liftMul p F S H (coordinateVector F b) (band q F W A zero) ≐ band q F W A b := by
  dsimp only [band]
  refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
  ipra_enter [hi] with [hp,fit] using [Fermat.subst_prime,subst_coordinateVector,subst_bandData]
  ipra_scope i sh Δ shifting [p,F,S,H,W,A,b]
  refine .andI ((band_weight F' A' zero i).eqTrans (band_weight _ _ _ _).eqSymm) ?_
  have basis := (band_basis (Γ := Δ) F' A' zero i).eqTrans (monomial_congr F' (zero_add i))
  have low := le_trans (le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left b' hi)) fit
  refine (product_congr _ _ _ (.eqRefl _) basis).eqTrans ?_
  exact (lift_mul_monomial _ _ _ _ _ _ hp low).eqTrans (band_basis F' A' b' i).eqSymm

#print axioms lift_band

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
