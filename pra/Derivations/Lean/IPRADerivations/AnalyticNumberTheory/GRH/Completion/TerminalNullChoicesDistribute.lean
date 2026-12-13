import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesSelect

/-! The scalar choice sum obeys the exact multiplication law, even if
the number of choices is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)
open RationalGaussianEmbedding (embed subst_embed embed_multiply)
open RationalGaussianRealPart (embedBody embed_sum embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open GaussianRationalSyntheticDivision (qmul_congr)
open private embed_row from IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : PTm 3)

theorem pick_sum_empty (M x : PTm n) :
    Γ ⊢[PRAAx] pickSum f M zero x ≐ scalarOne :=
  canonical_equal_of_embedding _ _ (sum_well_formed _ _ _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl _))
      ((pick_sum_embedding _ _ _ _).eqTrans
        ((GaussianRationalTupleExpansion.tuple_sum_zero _ _ _).eqTrans RationalGaussianEmbedding.embed_one.eqSymm))

theorem pick_sum_next (M i x : PTm n) :
    Γ ⊢[PRAAx] pickSum f M (succ i) x ≐
      multiply (pickSum f M i x) (RationalFiniteFubini.row f i M x) := by
  refine canonical_equal_of_embedding _ _ (sum_well_formed _ _ _) (RationalArithmetic.multiply_guard _ _) ?_
  refine (pick_sum_embedding _ _ _ _).eqTrans
    ((GaussianRationalTupleExpansion.tuple_sum_succ_total _ _ _ _).eqTrans ?_)
  exact (qmul_congr (pick_sum_embedding _ _ _ _).eqSymm (embed_row _ _ _ _).eqSymm).eqTrans
    (embed_multiply _ _).eqSymm

theorem pick_product_next (M i u x : PTm n) :
    Γ ⊢[PRAAx] pickProduct f M (succ i) u x ≐
      multiply (pickProduct f M i u x) (inst3 f i (digit M u i) x) :=
  (RationalScalarDeterminantGaussianEmbedding.product_succ _ _ _).eqTrans
    (multiply_congr (.eqRefl _) (choice_body_at _ _ _ _ _))

#print axioms pick_sum_empty
#print axioms pick_sum_next
#print axioms pick_product_next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
