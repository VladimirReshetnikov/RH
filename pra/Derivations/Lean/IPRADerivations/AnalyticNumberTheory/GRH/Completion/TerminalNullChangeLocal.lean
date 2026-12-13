import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullStraightProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalTupleExpansion

/-! One signed matrix coefficient, extended by zero in both the
marked and the retained index. Both checks are local to the site. -/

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

def keepDigit (i N x : PTm n) := sel (eqb (monus (succ i) N) zero) x qzero
ipra_subst keepDigit [sel,subst_qzero]

theorem keep_good (i N x : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] keepDigit i N x ≐ x :=
  sel_one (eqb_of_eq hi)

theorem keep_bad (i N x : PTm n) (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] keepDigit i N x ≐ qzero :=
  sel_zero (eqb_of_ne (.impI (le_lt_absurd _ hi.wk Prf.hyp0)))

def localChange (X s v i : PTm n) :=
  keepDigit v (retainedSize X s) (keepDigit i (tupleLocalSize X s)
    (integerScalar (cell (straightTable X s) v i)))
ipra_subst localChange

theorem local_change_at (X s v i : PTm n) (hv : Γ ⊢[PRAAx] lt v (retainedSize X s))
    (hi : Γ ⊢[PRAAx] lt i (tupleLocalSize X s)) :
    Γ ⊢[PRAAx] localChange X s v i ≐ integerScalar (cell (straightTable X s) v i) :=
  (keep_good _ _ _ hv).eqTrans (keep_good _ _ _ hi)

theorem keep_integral (i N x : PTm n) (h : Γ ⊢[PRAAx] integral x) :
    Γ ⊢[PRAAx] integral (keepDigit i N x) := by
  ipra_cases (lt_or_le i N) as [hi,bad] with [h]
  · exact integral_congr (keep_good _ _ _ hi).eqSymm h
  · exact integral_congr (keep_bad _ _ _ bad).eqSymm integral_zero

theorem local_change_integral (X s v i : PTm n) :
    Γ ⊢[PRAAx] integral (localChange X s v i) :=
  keep_integral _ _ _ (keep_integral _ _ _
    (integral_of_reading _ _ _ (recode_eq _ (signed_canonical _ _))))

#print axioms keep_good
#print axioms keep_bad
#print axioms local_change_at
#print axioms keep_integral
#print axioms local_change_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
