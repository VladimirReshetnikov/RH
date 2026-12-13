import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationGrid

/-! The rows of the signed grid give the integer coefficients reduced at the working precision. -/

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
open TerminalFillingPolynomialMinor (polynomialMinor subst_polynomialMinor signedWordsAtDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_row (p F S H X b N E m l i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p (succ H)
    Γ ⊢[PRAAx] rem (inst2 (oB grid) i (pairT (count m) (cellData p F S H X b N E m l))) q ≐
      rem (integerLift q (signedWordsAtDegree E b m i) * entry (term p F S H X b N i) l) q := by
  intro q
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) (succ H)
  refine (congrAp2 remF (oB_at _ _ _ _) (.eqRefl q)).eqTrans ?_
  refine Prf.eqTrans ?_ (congrAp2 remF (mul_comm _ _) (.eqRefl _))
  refine Prf.eqTrans ?_ (rem_mul_congr (Common.pos_of_one_le hq) (.eqRefl _)
    (lift_signed_sum q E b m i hq).eqSymm)
  refine rem_sum_factor _ signedAddressBody _ _ _ _ _ hq ?_
  dsimp only [q]
  ipra_enter [_hj] using [subst_term,subst_entry,subst_cellData,subst_addressParams]
  refine congrAp2 remF ?_ (.eqRefl _)
  exact (row_read _ _ _ _).eqTrans ((grid_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (signed_address_at _ _ _ _ _ _ _).eqSymm)))

theorem rows (p F S H X b N E m l : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hl : Γ ⊢[PRAAx] lt l F) :
    let q := pw p (succ H)
    let d := m*horizon E b m
    Γ ⊢[PRAAx] entry (value p F S H X b N (polynomialMinor E b m (horizon E b m)) d) l ≐
      rem (ap2 (sumF (oB grid)) (succ d) (pairT (count m) (cellData p F S H X b N E m l))) q := by
  intro q d
  refine (weighted_vector_at _ _ _ _ _ _ _ hl).eqTrans ?_
  refine rem_sum_congr _ _ _ _ _ (Common.pos_pw (Common.pos_of_two_le hp.andE₁) _) ?_
  dsimp only [q,d]
  ipra_enter [hi] with [hp] using [subst_prime,subst_data,subst_cellData,subst_horizon,subst_polynomialMinor,subst_count]
  refine Prf.eqTrans (congrAp2 remF (coord _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)) ?_
  refine Prf.eqTrans ?_ (signed_row _ _ _ _ _ _ _ _ _ _ _ hp).eqSymm
  have h := Common.le_of_lt_succ hi
  ipra_rw [exponent_inside _ _ _ h,computed_minor_coefficient_at_degree _ _ _ _ h] using [subst_integerLift]

#print axioms signed_row
#print axioms rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
