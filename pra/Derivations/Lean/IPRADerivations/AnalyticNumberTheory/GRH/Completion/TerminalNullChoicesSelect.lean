import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenCutoff
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalTupleExpansion

/-! Select one rational entry from each row. The existing tuple
expansion supplies the identity for their product after embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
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

def pickProduct (M i u x : PTm n) :=
  RationalScalarDeterminantGaussianEmbedding.product (choiceBody f) i (choiceData M u x)
ipra_subst pickProduct [RationalScalarDeterminantGaussianEmbedding.subst_product]

def pickBody : PTm 2 :=
  pickProduct f (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def pickSum (M i x : PTm n) :=
  RationalFiniteSum.sum (pickBody f) (pw M i) (GaussianRationalTupleExpansion.tupleData M i x)
ipra_subst pickSum [GaussianRationalTupleExpansion.subst_tupleData]

theorem pick_body_at (M i x u : PTm n) :
    Γ ⊢[PRAAx] inst2 (pickBody f) u (GaussianRationalTupleExpansion.tupleData M i x) ≐ pickProduct f M i u x := by
  ipra_eval [pickBody,GaussianRationalTupleExpansion.tupleData,subst_pickProduct]

theorem pick_product_embedding (M i u x : PTm n) :
    Γ ⊢[PRAAx] embed (pickProduct f M i u x) ≐
      GaussianRationalTupleExpansion.choiceProduct (embed f) M i u x := by
  simpa only [pickProduct,GaussianRationalTupleExpansion.choiceProduct,choiceBody,inst3,
    embedBody,subst_embed] using
    RationalScalarDeterminantGaussianEmbedding.product_embedding (Γ := Γ) (choiceBody f) i (choiceData M u x)

theorem pick_sum_embedding (M i x : PTm n) :
    Γ ⊢[PRAAx] embed (pickSum f M i x) ≐ GaussianRationalTupleExpansion.tupleSum (embed f) M i x := by
  refine (embed_sum _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  unfold GaussianRationalFiniteSum.termsEqual
  ipra_enter [_hu] using [GaussianRationalTupleExpansion.subst_tupleData]
  have e : ∀ (b : PTm 2) (u y : PTm (n+1)), inst2 (embedBody b) u y = embed (inst2 b u y) := by
    intros
    simp only [embedBody,inst2,subst_embed]
  rw [e]
  exact (embed_congr (pick_body_at _ _ _ _ _)).eqTrans
    ((pick_product_embedding _ _ _ _ _).eqTrans
      (GaussianRationalTupleExpansion.tuple_body_at _ _ _ _ _).eqSymm)

#print axioms pick_body_at
#print axioms pick_product_embedding
#print axioms pick_sum_embedding

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
