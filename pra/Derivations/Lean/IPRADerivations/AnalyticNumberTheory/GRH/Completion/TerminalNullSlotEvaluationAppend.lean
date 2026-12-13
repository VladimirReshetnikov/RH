import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationSingle
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAddress

/-! Appending one selected label multiplies by the corresponding input vector. -/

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
open TerminalFillingKronecker (label_power_sum_as_substitution label_counts_total_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem append (p F S H X T N E m w i a : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m w i) i N)
    (ha : Γ ⊢[PRAAx] lt a N) (hi : Γ ⊢[PRAAx] lt i T) :
    let b := succ T
    let e := termAddress E b m w i
    Γ ⊢[PRAAx] term p F S H X b N (e + pw b a) ≐
      liftMul p F S H (term p F S H X b N e) (entry X a) := by
  intro b e
  have h1 := MonomialValue.address_info E b m w i N h
  have range := MonomialValue.letter_range a N ha
  have h2 := (label_power_sum_as_substitution _ b _ _ range).eqSymm.eqTrans (MonomialValue.letter_power a b)
  have h3 := (congrAdd h1.andE₂ (label_counts_total_degree _ b _ _ range)).eqTrans
    (show Γ ⊢[PRAAx] i + one ≐ succ i by ipra_ring)
  have hb : Γ ⊢[PRAAx] le two b := (succ_monus_succ _ _).eqTrans (le_trans (Common.one_le_succ _) hi)
  refine (addresses p F S H X T N _ _ e _ hp hF h1.andE₁ h2
    (le_congr h3.eqSymm (.eqRefl _) hi)).eqTrans ?_
  refine (product_congr _ _ _ (.eqRefl _) (single p F S H X b N a hp hF hb ha)).eqTrans ?_
  refine (assoc p F S H _ _ _ hp hF).eqSymm.eqTrans ?_
  exact product_congr _ _ _ ((lift_comm p F S H _ _ hp hF).eqTrans
    (unit_fold LiftSubst.factor p F S H N _ hp hF)) (.eqRefl _)

#print axioms append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
