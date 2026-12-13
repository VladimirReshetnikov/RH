import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProjection

/-! Move the multiplier inside the coordinate expansion, projecting
only after each complete basis product has been formed. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at weighted_coordinate_single)
open HeckeColengthResidueUnitSearch (coordinateVector coordinate_vector_at subst_coordinateVector)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries product_fold_zero product_fold_succ)
open HeckeColengthMonicResidueRepack (product_vector_congr_residues)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (equalResidues subst_equalResidues rem_sum_factor)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected_vector_sum (p F S H Q A T l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (projectedSum p F S H Q A T l) (pw p (succ H)) ≐
      entry (liftMul p F S H A (wordVector p F S H T Q)) l := by
  have moved : Γ ⊢[PRAAx] liftMul p F S H A (wordVector p F S H T Q) ≐
      weightedVector projectWeight projectBasis (pw p (succ H)) F (pw F Q)
        (projectData p F S H Q A T) := by
    refine lift_weighted _ _ _ _ _ _ _ _ _ _ _ _ hp hF ?_
    ipra_enter [_hw] using [subst_wordVectorData,subst_projectData]
    exact .andI ((vector_word_weight _ _ _ _ _ _ _).eqTrans (project_weight_at _ _ _ _ _ _ _ _).eqSymm)
      ((product_congr _ _ _ (.eqRefl _) (vector_word_basis _ _ _ _ _ _ _)).eqTrans
        (project_basis_at _ _ _ _ _ _ _ _).eqSymm)
  exact ((entry_congr moved (.eqRefl l)).eqTrans (weighted_vector_at _ _ _ _ _ _ _ hl)).eqSymm

#print axioms projected_vector_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
