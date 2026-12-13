import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeMatrix

/-! Split a product along one marked word into its evaluation and
its signed change coefficient. Both factors use the very same digits. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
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
open RationalGaussianRealPart (real_zero embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply embed_recode subst_embed)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalFiniteSum (sum_congr_bounded)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalTupleExpansion (tuple_body_at expansion_total)
open GaussianRationalProductAlgebra (multiplyBody multiply_body_at product_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem choice_times (Y A : PTm 3) (D Q i x : PTm n) :
    Γ ⊢[PRAAx] choiceProduct (qmul Y A) D Q i x ≐
      qmul (choiceProduct Y D Q i x) (choiceProduct A D Q i x) := by
  refine Prf.eqTrans ?_ (product_multiply (choiceBody Y) (choiceBody A) Q (choiceData D i x))
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_choiceData]
  unfold inst3
  rw [subst_qmul]
  exact .eqRefl _

def wordFactor (X E v : PTm 1) : PTm 3 :=
  localChange (inst1 X (var 2)) (var 0)
    (digit (inst1 E (var 2)) (inst1 v (var 2)) (var 0)) (var 1)

theorem word_factor_at (X E v : PTm 1) (s j x : PTm n) :
    inst3 (wordFactor X E v) s j x =
      localChange (inst1 X x) s (digit (inst1 E x) (inst1 v x) s) j := by
  simp only [wordFactor,inst3,subst_localChange,subst_digit,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem word_change (X E v : PTm 1) (D Q i x : PTm n) :
    Γ ⊢[PRAAx] choiceProduct (wordFactor X E v) D Q i x ≐
      changeProduct (inst1 X x) Q D (inst1 E x) i (inst1 v x) := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_choiceData,subst_factorData,subst_inst1]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  refine (choice_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (change_term_at _ _ _ _ _ _).eqSymm)
  rw [word_factor_at]
  exact .eqRefl _

#print axioms choice_times
#print axioms word_factor_at
#print axioms word_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
