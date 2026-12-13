import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSlotEvaluationProduct

/-! A labelled filling and an additional minor satisfy the support hypotheses for multiplicativity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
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
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral filling_prefix_integral)
open GaussianRationalPolynomialProduct (product subst_product)
open GaussianRationalHorner (qzero subst_qzero)
open TerminalJetResidueProducts (rem_sum_factor)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon empty_filling_horizon filling_horizon_succ)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open private fold_zero fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_splits (p F S H X T N A r c i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A r N)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum A r r + sndT c) T)
    (hj : Γ ⊢[PRAAx] le j (columnDegree c (succ T))) :
    Γ ⊢[PRAAx] splits p F S H X (succ T) N (fillingPolynomial A (succ T) r) (columnMinor c (succ T))
      (fillingHorizon A (succ T) r) (columnDegree c (succ T)) i j := by
  unfold splits
  ipra_enter [hi,hc] with [hp,hF,labels,bounds,room,hj]
  have a := MonomialValue.filling_address A (succ T) r i N labels hi
  have b := MonomialValue.minor_address (succ T) N c j bounds hj hc
  exact addresses p F S H X T N _ _ i j hp hF a.andE₁ b.andE₁
    (le_congr (congrAdd a.andE₂ b.andE₂).eqSymm (.eqRefl _) room)

theorem adjoin (p F S H X T N A r c : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A r N)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum A r r + sndT c) T) :
    Γ ⊢[PRAAx] value p F S H X (succ T) N
      (product (fillingPolynomial A (succ T) r) (columnMinor c (succ T))
        (fillingHorizon A (succ T) r) (columnDegree c (succ T)))
      (fillingHorizon A (succ T) r + columnDegree c (succ T)) ≐
      liftMul p F S H
        (value p F S H X (succ T) N (fillingPolynomial A (succ T) r) (fillingHorizon A (succ T) r))
        (value p F S H X (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T))) := by
  refine product_value _ _ _ _ _ _ _ _ _ _ _ hp hF (filling_prefix_integral _ _ _) (filling_column_integral _ _) ?_
  unfold fits
  ipra_enter [_hi] with [hp,hF,labels,bounds,room] using [subst_prime,subst_compatible,subst_fillingHorizon,
    subst_columnDegree,subst_fillingPolynomial,subst_columnMinor,subst_traceHeightSum,
    subst_retainedLabelRange,subst_columnsLabelRange]
  unfold compatible
  ipra_enter [hj] with [hp,hF,labels,bounds,room] using [subst_prime,subst_splits,subst_fillingHorizon,
    subst_columnDegree,subst_fillingPolynomial,subst_columnMinor,subst_traceHeightSum,
    subst_retainedLabelRange,subst_columnsLabelRange]
  exact filling_splits _ _ _ _ _ _ _ _ _ _ _ _ hp hF labels bounds room (Common.le_of_lt_succ hj)

#print axioms filling_splits
#print axioms adjoin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SlotEvaluation
