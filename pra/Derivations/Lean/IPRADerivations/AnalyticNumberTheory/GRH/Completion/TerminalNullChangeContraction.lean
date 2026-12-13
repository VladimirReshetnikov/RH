import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeFactor

/-! Expand the product of local sums into one sum over marked
words. The column of the computed basis matrix gives this exact sum. -/

set_option autoImplicit false
set_option maxHeartbeats 2180000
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

private theorem embed_body_read (f : PTm 2) (i x : PTm n) :
    inst2 (embedBody f) i x = embed (inst2 f i x) := by
  simp only [embedBody,inst2,subst_embed]

variable (X Q D E v : PTm 1) (L : PTm 2) (Y : PTm 3)

def productReads (m d x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (pw m d)) ⟶
    embed (inst2 L (var 0) (Syn.shift x)) ≐
      choiceProduct Y (Syn.shift m) (Syn.shift d) (var 0) (Syn.shift x))

theorem weighted_choice (i x : PTm n)
    (h : Γ ⊢[PRAAx] embed (inst2 L i x) ≐ choiceProduct Y (inst1 D x) (inst1 Q x) i x) :
    Γ ⊢[PRAAx] embed (inst3 (TerminalJetChain.first L (guardWord Q D X (basisMatrix X Q D E)))
      i (inst1 v x) x) ≐
      choiceProduct (qmul Y (wordFactor X E v)) (inst1 D x) (inst1 Q x) i x := by
  rw [TerminalJetChain.first_at]
  refine (embed_multiply _ _).eqTrans (Prf.eqTrans ?_ (choice_times _ _ _ _ _ _).eqSymm)
  exact qmul_congr h ((basis_matrix_embed _ _ _ _ _ _ _).eqTrans (word_change _ _ _ _ _ _ _).eqSymm)

theorem matrix_choice_sum (x : PTm n)
    (h : Γ ⊢[PRAAx] productReads L Y (inst1 D x) (inst1 Q x) x) :
    Γ ⊢[PRAAx] embed (RationalFiniteFubini.column
      (TerminalJetChain.first L (guardWord Q D X (basisMatrix X Q D E)))
      (inst1 v x) (pw (inst1 D x) (inst1 Q x)) x) ≐
      GaussianRationalTupleExpansion.rowProduct (qmul Y (wordFactor X E v))
        (inst1 D x) (inst1 Q x) x := by
  refine (embed_sum _ _ _).eqTrans (Prf.eqTrans ?_ (expansion_total _ _ _ _).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_inst1,GaussianRationalTupleExpansion.subst_tupleData]
  have all := h.allOpen
  simp only [Syn.shift,pw,subst_ap2,subst_inst1] at all
  rw [embed_body_read]
  refine (embed_congr (GaussianRationalFubini.column_entry _ _ _ _)).eqTrans ?_
  exact (weighted_choice X Q D E v L Y _ _ (all.wk.impE hi)).eqTrans
    (GaussianRationalTupleExpansion.tuple_body_at _ _ _ _ _).eqSymm

#print axioms weighted_choice
#print axioms matrix_choice_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
