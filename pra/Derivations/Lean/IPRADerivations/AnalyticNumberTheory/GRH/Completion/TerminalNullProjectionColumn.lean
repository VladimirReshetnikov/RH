import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionSamples

/-! An independent basis factor can be taken outside the sum over projection indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData tuple_body_at expansion_total rowProduct subst_rowProduct)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (column columnBody row rowBody column_entry row_entry fubini
  column_sum_at row_sum_at rowFirst columnFirst subst_column)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (D Q : PTm 1) (W : PTm 2) (Y A : PTm 3)

theorem sample_times (t i x : PTm n) :
    Γ ⊢[PRAAx] inst3 (samples D Q W (qmul Y (fixedFactors A))) t i x ≐
      qmul (choiceProduct A (inst1 D x) (inst1 Q x) i x) (inst3 (samples D Q W Y) t i x) := by
  rw [samples_at,samples_at]
  refine Prf.eqTrans ?_ (qmul_commutative _ _).eqSymm
  refine Prf.eqTrans ?_ (qmul_associative _ _ _).eqSymm
  exact qmul_congr (.eqRefl _) ((choice_times _ _ _ _ _ _).eqTrans
    (qmul_congr (.eqRefl _) (fixed_choice _ _ _ _ _ _)))

theorem sample_column (i T x : PTm n) :
    Γ ⊢[PRAAx] column (samples D Q W (qmul Y (fixedFactors A))) i T x ≐
      qmul (choiceProduct A (inst1 D x) (inst1 Q x) i x) (column (samples D Q W Y) i T x) := by
  unfold column
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_choiceProduct,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)
  exact (sample_times D Q W Y A _ _ _).eqTrans (qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm)

#print axioms sample_times
#print axioms sample_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
