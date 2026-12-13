import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeProduct

/-! A bad digit in either word annihilates the entire matrix entry.
Thus the additional word validity check used for detection is redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_zero_at)
open TerminalIntegralCoefficientCertificate (integerScalar subst_integerScalar)
open SourceCoefficientReductionIntegerReading (integral integral_mul integral_zero integral_congr
  integral_of_reading subst_integral)
open SourceCoefficientReductionSignedScalar (signed_canonical)
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (X Q D E i v s : PTm n)

theorem change_product_bad_row (hs : Γ ⊢[PRAAx] lt s Q)
    (bad : Γ ⊢[PRAAx] le (tupleLocalSize X s) (digit D i s)) :
    Γ ⊢[PRAAx] changeProduct X Q D E i v ≐ qzero := by
  refine product_zero_at _ _ _ _ hs ((change_term_at _ _ _ _ _ _).eqTrans ?_)
  ipra_cases (lt_or_le (digit E v s) (retainedSize X s)) as [ok,no] with [bad]
  · exact (keep_good _ _ _ ok).eqTrans (keep_bad _ _ _ bad)
  · exact keep_bad _ _ _ no

theorem change_product_bad_column (hs : Γ ⊢[PRAAx] lt s Q)
    (bad : Γ ⊢[PRAAx] le (retainedSize X s) (digit E v s)) :
    Γ ⊢[PRAAx] changeProduct X Q D E i v ≐ qzero :=
  product_zero_at _ _ _ _ hs ((change_term_at _ _ _ _ _ _).eqTrans (keep_bad _ _ _ bad))

theorem change_product_rejected (bad : Γ ⊢[PRAAx] neg (firstBadSite Q D X i ≐ Q)) :
    Γ ⊢[PRAAx] changeProduct X Q D E i v ≐ qzero := by
  have spec := Search.search_spec (Γ := Γ) (f := tupleGapBody) Q zero (pairT D (pairT X i))
  ipra_cases (lt_or_eq_of_le spec.andE₁) as [hs,eq] with [spec,bad]
  · have hit := spec.andE₂.andE₁.impE hs
    exact change_product_bad_row X Q D E i v _ hs ((tuple_gap_body D X i _).eqSymm.eqTrans hit)
  · exact .botE _ (bad.impE eq)

#print axioms change_product_bad_row
#print axioms change_product_bad_column
#print axioms change_product_rejected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
