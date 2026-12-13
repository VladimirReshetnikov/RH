import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeZero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBasisComparison

/-! Transpose the integral expansion coefficients into the rational
matrix acting on the jets. Recover the full Gaussian product after
applying the guard used by the Schur detector. -/

set_option autoImplicit false
set_option maxHeartbeats 2080000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (X Q D E : PTm 1)

def basisMatrix : PTm 3 :=
  fstT (changeProduct (inst1 X (var 2)) (inst1 Q (var 2)) (inst1 D (var 2)) (inst1 E (var 2))
    (var 0) (var 1))

theorem basis_matrix_at (i v x : PTm n) :
    inst3 (basisMatrix X Q D E) i v x =
      fstT (changeProduct (inst1 X x) (inst1 Q x) (inst1 D x) (inst1 E x) i v) := by
  simp only [basisMatrix,inst3,subst_fstT,subst_changeProduct,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem basis_unchanged (i v x : PTm n) :
    Γ ⊢[PRAAx] inst3 (guardWord Q D X (basisMatrix X Q D E)) i v x ≐
      inst3 (basisMatrix X Q D E) i v x := by
  rw [guard_word_at,basis_matrix_at]
  ipra_cases (eq_or_ne (firstBadSite (inst1 Q x) (inst1 D x) (inst1 X x) i) (inst1 Q x))
    as [ok,bad]
  · exact sel_one (eqb_of_eq ok)
  · exact (sel_zero (eqb_of_ne bad)).eqTrans ((congrFst
      (change_product_rejected _ _ _ _ _ _ bad)).eqTrans real_zero).eqSymm

theorem basis_matrix_embed (i v x : PTm n) :
    Γ ⊢[PRAAx] embed (inst3 (guardWord Q D X (basisMatrix X Q D E)) i v x) ≐
      changeProduct (inst1 X x) (inst1 Q x) (inst1 D x) (inst1 E x) i v := by
  refine (embed_congr (basis_unchanged _ _ _ _ _ _ _)).eqTrans ?_
  rw [basis_matrix_at]
  let z := changeProduct (inst1 X x) (inst1 Q x) (inst1 D x) (inst1 E x) i v
  have canon : Γ ⊢[PRAAx] recode z ≐ z := recode_eq _ (product_canonical _ _ _)
  have h := canon.eqSymm.eqTrans (change_product_integral _ _ _ _ _ _)
  exact (embed_congr ((congrFst h).eqTrans (fst_pair _ _))).eqTrans
    ((embed_recode _).eqTrans h.eqSymm)

#print axioms basis_matrix_at
#print axioms basis_unchanged
#print axioms basis_matrix_embed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
