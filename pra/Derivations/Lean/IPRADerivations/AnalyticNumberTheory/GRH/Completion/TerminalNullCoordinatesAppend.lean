import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesWord

/-! Appending a digit multiplies the scalar weight by one coordinate
and the vector by the associated basis element. -/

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

theorem word_weight_append (F T Q w v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hw : Γ ⊢[PRAAx] lt w (pw F Q)) (hv : Γ ⊢[PRAAx] lt v F) :
    Γ ⊢[PRAAx] wordWeight F T (succ Q) (pw F Q * v + w) ≐
      entry (entry T Q) v * wordWeight F T Q w := by
  have e : Γ ⊢[PRAAx] pw F Q * v + w ≐ append F Q w v := by unfold append; ipra_ring
  ipra_rw [e] using [subst_wordWeight]
  refine (SumTactics.prod_succ' _ _ _).eqTrans (Prf.eqTrans ?_ (mul_comm _ _))
  exact congrMul (word_weight_prefix _ _ _ _ _ hF) ((word_weight_at _ _ _ _).eqTrans
    (entry_congr (.eqRefl _) (digit_new _ _ _ _ hF hw hv)))

theorem word_basis_append (p F S H Q w v : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hw : Γ ⊢[PRAAx] lt w (pw F Q)) (hv : Γ ⊢[PRAAx] lt v F) :
    Γ ⊢[PRAAx] wordBasis p F S H (succ Q) (pw F Q * v + w) ≐
      liftMul p F S H (wordBasis p F S H Q w) (coordinateVector F v) := by
  have e : Γ ⊢[PRAAx] pw F Q * v + w ≐ append F Q w v := by unfold append; ipra_ring
  ipra_rw [e] using [subst_wordBasis]
  refine (product_fold_succ _ _ _ _ _ _ _).eqTrans ?_
  exact product_congr _ _ _ (word_basis_prefix _ _ _ _ _ _ _ hF) ((word_basis_at _ _ _).eqTrans
    (monomial_congr _ (digit_new _ _ _ _ hF hw hv)))

#print axioms word_weight_append
#print axioms word_basis_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
