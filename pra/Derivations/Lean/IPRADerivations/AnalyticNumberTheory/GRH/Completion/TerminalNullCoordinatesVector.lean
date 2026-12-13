import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesWord

/-! Pack the weighted sum of all coordinate words into the lifted algebra.
The length of the word range is the full power of the degree. -/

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

def wordVectorData (p F S H T Q : PTm n) := pairT (pairT p F) (pairT (pairT S H) (pairT T Q))
ipra_subst wordVectorData

def vectorWordWeight : PTm 2 :=
  let v := sndT (sndT (var 1))
  wordWeight (sndT (fstT (var 1))) (fstT v) (sndT v) (var 0)

def vectorWordBasis : PTm 2 :=
  let v := fstT (var 1)
  let z := fstT (sndT (var 1))
  wordBasis (fstT v) (sndT v) (fstT z) (sndT z) (sndT (sndT (sndT (var 1)))) (var 0)

def wordVector (p F S H T Q : PTm n) :=
  weightedVector vectorWordWeight vectorWordBasis (pw p (succ H)) F (pw F Q) (wordVectorData p F S H T Q)
ipra_subst wordVector

theorem vector_word_weight (p F S H T Q w : PTm n) :
    Γ ⊢[PRAAx] inst2 vectorWordWeight w (wordVectorData p F S H T Q) ≐ wordWeight F T Q w := by
  ipra_eval [vectorWordWeight,wordVectorData,subst_wordWeight]

theorem vector_word_basis (p F S H T Q w : PTm n) :
    Γ ⊢[PRAAx] inst2 vectorWordBasis w (wordVectorData p F S H T Q) ≐ wordBasis p F S H Q w := by
  ipra_eval [vectorWordBasis,wordVectorData,subst_wordBasis]

theorem word_vector_term_at (p F S H T Q l w : PTm n) :
    Γ ⊢[PRAAx] inst2 (coordinateBody vectorWordWeight vectorWordBasis) w
      (pairT (wordVectorData p F S H T Q) l) ≐ wordWeight F T Q w * entry (wordBasis p F S H Q w) l :=
  (coordinate_body_at _ _ _ _ _).eqTrans (congrMul (vector_word_weight _ _ _ _ _ _ _)
    (entry_congr (vector_word_basis _ _ _ _ _ _ _) (.eqRefl _)))

#print axioms vector_word_weight
#print axioms vector_word_basis
#print axioms word_vector_term_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
