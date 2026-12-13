import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBandFold

/-! Separate scalar weights and lifted basis products for a word of
coordinate choices. The basis product uses the original monic reduction. -/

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
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append digit_before digit_new subst_append)
open HeckeColengthResidueAlgebra (product_fold_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def wordWeightBody : PTm 2 :=
  entry (entry (fstT (sndT (var 1))) (var 0)) (digit (fstT (var 1)) (sndT (sndT (var 1))) (var 0))

def wordWeight (F T Q w : PTm n) :=
  ap2 (prodF wordWeightBody) Q (pairT F (pairT T w))
ipra_subst wordWeight

def wordBasisBody : PTm 2 :=
  coordinateVector (fstT (var 1)) (digit (fstT (var 1)) (sndT (var 1)) (var 0))

def wordBasis (p F S H Q w : PTm n) :=
  liftedProduct wordBasisBody p F S H Q (pairT F w)
ipra_subst wordBasis

theorem word_weight_at (F T w s : PTm n) :
    Γ ⊢[PRAAx] inst2 wordWeightBody s (pairT F (pairT T w)) ≐ entry (entry T s) (digit F w s) := by
  ipra_eval [wordWeightBody,subst_entry,subst_digit]

theorem word_basis_at (F w s : PTm n) :
    Γ ⊢[PRAAx] inst2 wordBasisBody s (pairT F w) ≐ coordinateVector F (digit F w s) := by
  ipra_eval [wordBasisBody,subst_coordinateVector,subst_digit]

theorem word_weight_prefix (F T Q w v : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordWeight F T Q (append F Q w v) ≐ wordWeight F T Q w := by
  refine prod_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [hF] using [subst_pairT,subst_append]
  refine (word_weight_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (word_weight_at _ _ _ _).eqSymm)
  exact entry_congr (.eqRefl _) (digit_before _ _ _ _ _ hF hs)

theorem word_basis_prefix (p F S H Q w v : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] wordBasis p F S H Q (append F Q w v) ≐ wordBasis p F S H Q w := by
  refine product_fold_congr_bounded _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hs] with [hF] using [subst_pairT,subst_append]
  refine (word_basis_at _ _ _).eqTrans (Prf.eqTrans ?_ (word_basis_at _ _ _).eqSymm)
  exact monomial_congr _ (digit_before _ _ _ _ _ hF hs)

#print axioms word_weight_at
#print axioms word_basis_at
#print axioms word_weight_prefix
#print axioms word_basis_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
