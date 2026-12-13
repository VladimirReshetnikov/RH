import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPivotVector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotProduct

/-! For each input column of a filling, extract the live label and
height bounds and read the actual lifted determinant as the integral
coefficient vector used in the filling fold. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound subst_count)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (subst_exponentCoefficient)
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum forwardHeightBody)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open TerminalFillingPolynomialMinor (selected_label_at subst_selectedLabelWord)
open TerminalFillingKronecker (labelRange)
open TerminalFillingPolynomialProduct (fillingHorizon filling_horizon_succ)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral minor_coefficient_integral)
open SourceCoefficientReductionIntegerReading (subst_integral)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange columns_label_range_at)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open private horizon_mono from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotProduct
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_column_labels (A d N i : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A d N) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] retainedLabelRange (fstT (entry A i)) (sndT (entry A i)) N := by
  unfold retainedLabelRange labelRange
  ipra_enter [_hs,hk] with [labels,hi] using [subst_columnsLabelRange,subst_entry,subst_wordCode,
    subst_count,subst_selectedLabelWord]
  exact lt_congr (selected_label_at _ _ _ _ (var 0) hk).eqSymm (.eqRefl _)
    (columns_label_range_at _ _ _ _ _ (var 0) labels hi (digit_bound _ _ _ hk) hk)

theorem filling_column_height (A d T i : PTm n)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] le (sndT (entry A i)) T := by
  have total := le_congr (full_trace_height_sum A d) (.eqRefl _) radix
  have term := sum_term_le forwardHeightBody (x := A) hi
  simpa only [forwardHeightBody,inst2,subst_entry,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using le_trans term total

theorem filling_column_integral (c b : PTm n) :
    Γ ⊢[PRAAx] prefixIntegral (columnMinor c b) (columnDegree c b) := by
  unfold prefixIntegral
  ipra_enter [_he] using [subst_columnMinor,subst_columnDegree,subst_exponentCoefficient,subst_integral]
  exact minor_coefficient_integral _ _ _ _

theorem filling_prefix_room (F W A b d i : PTm n)
    (hdeg : Γ ⊢[PRAAx] lt (W*fillingHorizon A b d) F) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] lt (W*(fillingHorizon A b i + columnDegree (entry A i) b)) F :=
  lt_congr (congrMul (.eqRefl W) (filling_horizon_succ A b i)) (.eqRefl _)
    (lt_of_le_of_lt (mul_le_mul_left W (horizon_mono A b _ d hi)) hdeg)

def fillingDet (p F S H J b c : PTm n) :=
  liftDet p F S H (monomialMatrix p F J b (fstT c) (sndT c)) (sndT c)
ipra_subst fillingDet [subst_liftDet,subst_monomialMatrix]

theorem filling_column_vector (p F S H J A T d N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le (pw p J * pw (succ T) N) F)
    (labels : Γ ⊢[PRAAx] columnsLabelRange A d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum A d d) T) (hi : Γ ⊢[PRAAx] lt i d) :
    let b := succ T
    let c := entry A i
    Γ ⊢[PRAAx] fillingDet p F S H J b c ≐
      polynomialVector (pw p (succ H)) F (pw p J) (columnMinor c b) (columnDegree c b) :=
  determinant_vector p F S H J _ T _ N hp hF (filling_column_height A d T i radix hi)
    (filling_column_labels A d N i labels hi)

#print axioms filling_column_labels
#print axioms filling_column_height
#print axioms filling_column_integral
#print axioms filling_prefix_room
#print axioms filling_column_vector

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
