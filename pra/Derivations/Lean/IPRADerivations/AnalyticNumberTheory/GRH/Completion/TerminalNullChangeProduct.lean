import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeLocal

/-! Take the product of the signed local entries along two words.
The marked word indexes the row of the transposed change of basis. -/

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

def factorData (X E v : PTm n) := pairT X (pairT E v)
ipra_subst factorData

def changeFactor : PTm 3 :=
  let a := sndT (var 2)
  localChange (fstT (var 2)) (var 0) (digit (fstT a) (sndT a) (var 0)) (var 1)

theorem change_factor_at (X E v s i : PTm n) :
    Γ ⊢[PRAAx] inst3 changeFactor s i (factorData X E v) ≐
      localChange X s (digit E v s) i := by
  ipra_eval [changeFactor,factorData,subst_localChange,subst_digit]

def changeProduct (X Q D E i v : PTm n) :=
  choiceProduct changeFactor D Q i (factorData X E v)
ipra_subst changeProduct

theorem change_term_at (X D E i v s : PTm n) :
    Γ ⊢[PRAAx] inst2 (choiceBody changeFactor) s (choiceData D i (factorData X E v)) ≐
      localChange X s (digit E v s) (digit D i s) :=
  (choice_body_at _ _ _ _ _).eqTrans (change_factor_at _ _ _ _ _)

theorem change_product_integral (X Q D E i v : PTm n) :
    Γ ⊢[PRAAx] integral (changeProduct X Q D E i v) := by
  ipra_induct_upto Q using
    [subst_integral,subst_changeProduct]
  · exact integral_congr (GaussianRationalFiniteProduct.product_zero _ _).eqSymm
      SourceCoefficientReductionIntegerReading.integral_one
  · ipra_step [ih,_hs] using [subst_integral,subst_changeProduct]
    exact integral_congr (GaussianRationalFiniteProduct.product_succ _ _ _).eqSymm
      (integral_mul _ _ ih (integral_congr (change_term_at _ _ _ _ _ _).eqSymm
        (local_change_integral _ _ _ _)))

#print axioms change_factor_at
#print axioms change_term_at
#print axioms change_product_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
