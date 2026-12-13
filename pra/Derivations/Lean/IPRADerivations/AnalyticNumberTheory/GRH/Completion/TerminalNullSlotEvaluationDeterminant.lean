import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationWord
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationColumns

/-! Read the signed determinant using the columns of the grid. -/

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
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open private retained_label_range_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingCofactorCoefficient

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem determinant_at (p F S H X T N E m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let b := succ T
    let q := pw p (succ H)
    let d := m*horizon E b m
    Γ ⊢[PRAAx] entry (liftDet p F S H (evaluation X E m) m) l ≐
      rem (ap2 (sumF (pB grid)) (count m) (pairT (succ d) (cellData p F S H X b N E m l))) q := by
  intro b q d
  let P := liftPacket p F S H
  have fields := lift_fields (Γ := Γ) p F S H
  have live := lt_congr (.eqRefl _) fields.andE₂.eqSymm hl
  refine .eqTrans ?_ (congrAp2 remF (.eqRefl _) fields.andE₁)
  apply residue_determinant_as_signed_sum_at (pB grid) (modulus P) (productTable P (liftTensor p F H))
    (width P) (unit P) (evaluation X E m) m l (pairT (succ d) (cellData p F S H X b N E m l)) live
  dsimp only [d,P,b]
  ipra_enter [hs] with [hp,hF,hm,labels] using [subst_prime,subst_retainedLabelRange,subst_horizon,
    subst_count,subst_cellData,subst_evaluation,subst_liftPacket,subst_liftTensor,
    subst_productTable,subst_unit,width,modulus]
  ipra_scope s sh Δ shifting [p,F,S,H,X,E,T,m,N,l]
  have range := retained_label_range_at E' m' N' s labels hs
  have prod := word p' F' S' H' X' T' N' E' m' _ hp hF range hm
  have sign : Δ ⊢[PRAAx] signTerm (pw p' (succ H')) m' s ≐
      signTerm (modulus (liftPacket p' F' S' H')) m' s := by
    ipra_rw [(lift_fields (Γ := Δ) p' F' S' H').andE₁] using [subst_signTerm]
  exact (signed_column p' F' S' H' X' (succ T') N' E' m' l' s).eqTrans
    (congrMul sign (entry_congr prod.eqSymm (.eqRefl _)))

#print axioms determinant_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
