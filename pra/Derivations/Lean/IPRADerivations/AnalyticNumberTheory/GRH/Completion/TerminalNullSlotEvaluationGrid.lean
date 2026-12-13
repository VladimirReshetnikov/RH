import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationValue

/-! A grid indexed by exponent and permutation word, read one vector coordinate at a time. -/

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

theorem row_read (g : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB g) j (pairT i x) ≐ inst3 g i j x := by
  rw [inst2_rowB]
  exact congrInst3 g (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

theorem col_read (g : PTm 3) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB g) i (pairT j x) ≐ inst3 g i j x := by
  rw [inst2_colB]
  exact congrInst3 g (.eqRefl _) (fst_pair _ _) (snd_pair _ _)

def cellData (p F S H X b N E m l : PTm n) :=
  pairT (point p F S H X b N) (pairT (pairT E m) l)
ipra_subst cellData

def grid : PTm 3 :=
  let a := fstT (fstT (var 2))
  let r := fstT (fstT a)
  let z := sndT (fstT a)
  let E := fstT (fstT (sndT (var 2)))
  let m := sndT (fstT (sndT (var 2)))
  let X := fstT (sndT a)
  let b := sndT (sndT a)
  let N := sndT (fstT (var 2))
  signedAddress (pw (fstT r) (succ (sndT z))) one E b m (var 0) (var 1) *
    entry (term (fstT r) (sndT r) (fstT z) (sndT z) X b N (var 0)) (sndT (sndT (var 2)))

theorem grid_at (p F S H X b N E m l i j : PTm n) :
    Γ ⊢[PRAAx] inst3 grid i j (cellData p F S H X b N E m l) ≐
      signedAddress (pw p (succ H)) one E b m i j * entry (term p F S H X b N i) l := by
  ipra_eval [grid,cellData,point,params,subst_signedAddress,subst_entry,subst_term]

#print axioms row_read
#print axioms col_read
#print axioms grid_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
