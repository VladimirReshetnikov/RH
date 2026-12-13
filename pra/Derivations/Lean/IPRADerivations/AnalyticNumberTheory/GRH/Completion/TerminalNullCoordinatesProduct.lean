import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesSuccessor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesEmpty

/-! Expand a product over all coordinate words in the lifted monic
algebra, then project through an arbitrary common multiplier. -/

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

theorem word_vector_product (p F S H T Q : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordVector p F S H T Q ≐ bandProduct p F S H T Q := by
  ipra_induct_upto Q using [subst_wordVector,subst_bandProduct]
  · exact word_vector_empty _ _ _ _ _ hp hF
  · ipra_step [ih,_hs] with [hp,hF] using [Fermat.subst_prime,subst_wordVector,subst_bandProduct]
    refine (word_vector_next _ _ _ _ _ _ hp hF).eqTrans ?_
    exact (product_congr _ _ _ ih (.eqRefl _)).eqTrans (band_product_succ _ _ _ _ _ _).eqSymm

theorem projected_product (p F S H Q A T l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] rem (projectedSum p F S H Q A T l) (pw p (succ H)) ≐
      entry (liftMul p F S H A (bandProduct p F S H T Q)) l :=
  (projected_vector_sum _ _ _ _ _ _ _ _ hp hF hl).eqTrans (entry_congr
    (product_congr _ _ _ (.eqRefl _) (word_vector_product _ _ _ _ _ _ hp hF)) (.eqRefl _))

#print axioms word_vector_product
#print axioms projected_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
