import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationRows

/-! Each permutation contributes only at its own encoded address. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem single_sum (f : PTm 2) (N a u x : PTm n) (ha : Γ ⊢[PRAAx] lt a N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ eqb (Syn.shift a) (var 0) * Syn.shift u)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ u := by
  refine Prf.eqTrans ?_ (sum_delta (var 1) (x := u) ha)
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi]
  rw [inst2_dB]
  simp only [inst2,Syn.subst_var,Matrix.cons_val_one]
  refine (h.allOpen.wk.impE hi).eqTrans ?_
  ipra_rw [fst_pair,snd_pair]

theorem signed_column (p F S H X b N E m l s : PTm n) :
    let v := termAddress E b m (wordCode m s) m
    let d := m*horizon E b m
    let q := pw p (succ H)
    Γ ⊢[PRAAx] inst2 (pB grid) s (pairT (succ d) (cellData p F S H X b N E m l)) ≐
      signTerm q m s * entry (term p F S H X b N v) l := by
  intro v d q
  have fit := term_address_bound (Γ := Γ) E b m _ (wordCode m s) m (horizon_covers _ _ _) (le_refl _)
  refine (pB_at _ _ _ _).eqTrans (single_sum _ _ v _ _ (Order.lt_succ_of_le fit) ?_)
  dsimp only [q,d,v]
  ipra_enter [_hi] using [subst_horizon,subst_cellData,subst_termAddress,subst_wordCode,
    subst_entry,subst_term,subst_signTerm]
  ipra_scope i sh Δ shifting [p,F,S,H,X,b,N,E,m,l,s]
  let a := termAddress E' b' m' (wordCode m' s') m'
  refine (col_read _ _ _ _).eqTrans ((grid_at _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  have sign := signed_address_scaled (Γ := Δ) (pw p' (succ H')) one E' b' m' i s' (le_refl _)
  ipra_rw [one_mul] at sign using [subst_signedAddress]
  ipra_rw [sign]
  ipra_cases (eq_or_ne a i) as [same,diff]
  · refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (congrMul (.eqRefl _)
      (entry_congr (term_congr p' F' S' H' X' b' N' same.eqSymm) (.eqRefl l'))))
    exact (congrMul (mul_comm _ _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)
  · exact (mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne diff))).eqTrans
      (mul_eq_zero_of_left (eqb_of_ne diff)).eqSymm

#print axioms single_sum
#print axioms signed_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
