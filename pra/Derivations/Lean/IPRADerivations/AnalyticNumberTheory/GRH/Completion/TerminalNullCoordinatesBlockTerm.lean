import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesAppend

/-! A term of an appended block separates into the new scalar
coordinate and the projection of the preceding basis product. -/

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

def wordCoordinate := coordinateBody vectorWordWeight vectorWordBasis

def wordBlock (p F S H T Q l v : PTm n) :=
  pairT (pw F Q * v) (pairT (wordVectorData p F S H T (succ Q)) l)
ipra_subst wordBlock

theorem word_block_term (p F S H T Q l v w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hv : Γ ⊢[PRAAx] lt v F) (hw : Γ ⊢[PRAAx] lt w (pw F Q)) :
    Γ ⊢[PRAAx] inst2 (offB wordCoordinate) w (wordBlock p F S H T Q l v) ≐
      entry (entry T Q) v * inst2 projectedTerm w
        (pairT (projectData p F S H Q (coordinateVector F v) T) l) := by
  refine (inst2_offB_pair _ _ _ _).eqTrans ((word_vector_term_at _ _ _ _ _ _ _ _).eqTrans ?_)
  have change := (word_basis_append p F S H Q w v hF hw hv).eqTrans (lift_comm _ _ _ _ _ _ hp hF)
  refine (congrMul (word_weight_append _ _ _ _ _ hF hw hv) (entry_congr change (.eqRefl _))).eqTrans ?_
  exact (mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (projected_term_at _ _ _ _ _ _ _ _ _).eqSymm)

#print axioms word_block_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
