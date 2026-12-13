import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationWidth

/-! Arbitrary lifted entries may replace the labels in a polynomial minor. -/

set_option autoImplicit false
set_option maxHeartbeats 470000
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
open TerminalFillingPolynomialMinor (polynomialMinor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_at (p F S H X T N E m l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le m T) (labels : Γ ⊢[PRAAx] retainedLabelRange E m N)
    (hl : Γ ⊢[PRAAx] lt l F) :
    let b := succ T
    let d := horizon E b m
    Γ ⊢[PRAAx] entry (value p F S H X b N (polynomialMinor E b m d) (m*d)) l ≐
      entry (liftDet p F S H (evaluation X E m) m) l :=
  (rows p F S H X (succ T) N E m l hp hl).eqTrans
    ((congrAp2 remF (fubini grid _ _ _) (.eqRefl _)).eqTrans (determinant_at p F S H X T N E m l hp hF hm labels hl).eqSymm)

theorem minor (p F S H X T N c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le (sndT c) T)
    (labels : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N) :
    Γ ⊢[PRAAx] value p F S H X (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T)) ≐
      ReplaySource.column p F S H X c := by
  refine value_eq p F S H X (succ T) N _ _ (width (liftPacket p F S H)) _
    ⟨_,_,rfl⟩ (lift_fields p F S H).andE₂ ?_
  ipra_enter [hl] with [hp,hF,hm,labels] using [subst_prime,subst_value,subst_columnMinor,subst_columnDegree,
    subst_retainedLabelRange,ReplaySource.subst_column]
  exact minor_at _ _ _ _ _ _ _ _ _ _ hp hF hm labels hl

#print axioms minor_at
#print axioms minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
