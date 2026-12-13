import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAppend

/-! Evaluate a Leibniz word under an arbitrary assignment of lifted vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_zero product_fold_succ product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open LiftSubst (monomial subst_monomial monomial_zero monomial_succ factor factor_at params subst_params)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open TerminalFillingKronecker (substitutedExponent totalDegree digit_of_exponent_sum labelRange subst_labelRange)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at weightedCoordinate)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord termAddress subst_termAddress
  term_address_succ term_address_zero term_address_bound horizon subst_horizon horizon_covers computed_minor_coefficient_at_degree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open HeckeColengthResidueDeterminant (signTerm subst_signTerm residue_determinant_as_signed_sum_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count digit digit_bound)
open MinorSubst (evaluation subst_evaluation evaluation_at)
open TerminalJetResidueProducts (rem_sum_factor)
open HeckeColengthResidueDeterminant (factorBody factorData subst_factorData factor_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word (p F S H X T N E m u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (bounds : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u m) m N)
    (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] liftedProduct factorBody p F S H m (factorData (evaluation X E m) m u) ≐
      term p F S H X (succ T) N (termAddress E (succ T) m u m) := by
  suffices aux : ∀ i, (Γ ⊢[PRAAx] le i m) →
      (Γ ⊢[PRAAx] liftedProduct factorBody p F S H i (factorData (evaluation X E m) m u) ≐
        term p F S H X (succ T) N (termAddress E (succ T) m u i)) from aux m (le_refl _)
  intro i hi
  ipra_induct_upto i using [subst_liftedProduct,subst_factorData,subst_evaluation,subst_term,subst_termAddress]
  · exact (product_fold_zero factorBody _ _ _ _ _).eqTrans
      ((term_congr _ _ _ _ _ _ _ (term_address_zero _ _ _ _)).eqTrans (empty _ _ _ _ _ _ _ hp hF)).eqSymm
  · ipra_step [ih,hj] with [bounds,hp,hF,hm,hi] using [subst_liftedProduct,subst_factorData,
      subst_evaluation,subst_term,subst_termAddress,subst_labelRange,subst_selectedLabelWord,subst_prime]
    have hq := lt_of_lt_of_le hj hi
    have hr := MonomialValue.initial_labels _ _ _ _ _ bounds (le_of_lt hq)
    have label := MonomialValue.selected_bound _ _ _ _ _ bounds hq
    refine (product_fold_succ factorBody _ _ _ _ _ _).eqTrans ((product_congr _ _ _ ih
      ((factor_body_at _ _ _ _).eqTrans (evaluation_at _ _ _ _ _ (digit_bound _ _ _ hq) hq))).eqTrans ?_)
    exact (append _ _ _ _ _ _ _ _ _ _ _ _ hp hF hr label (lt_of_lt_of_le hq hm)).eqSymm.eqTrans
      (term_congr _ _ _ _ _ _ _ (term_address_succ _ _ _ _ _).eqSymm)

#print axioms word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
