import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionInterchange

/-! Commute the signed basis change with linear combinations of complete products. -/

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

variable (X Q D E v : PTm 1) (L W : PTm 2) (Y : PTm 3)

private theorem embed_entry (f : PTm 2) (i x : PTm n) :
    inst2 (embedBody f) i x = embed (inst2 f i x) := by
  simp only [embedBody,inst2,subst_embed]

theorem matrix_projection (T x : PTm n)
    (read : Γ ⊢[PRAAx] projectedReads D Q W Y L T x) :
    Γ ⊢[PRAAx] embed (RationalFiniteFubini.column
      (TerminalJetChain.first L (guardWord Q D X (basisMatrix X Q D E)))
      (inst1 v x) (pw (inst1 D x) (inst1 Q x)) x) ≐
      GaussianRationalFiniteSum.sum
        (sampleValues D Q W (qmul Y (fixedFactors (wordFactor X E v)))) T x := by
  refine (embed_sum _ _ _).eqTrans (Prf.eqTrans ?_ (projected_sum _ _ _ _ _ _))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_pairT,subst_inst1]
  have h := read.allOpen
  simp only [Syn.shift,pw,subst_ap2,subst_inst1] at h
  rw [embed_entry,← GaussianRationalFubini.column_sum_body_at]
  refine (embed_congr (column_entry _ _ _ _)).eqTrans (Prf.eqTrans ?_ (column_sum_at _ _ _ _).eqSymm)
  rw [TerminalJetChain.first_at]
  refine (embed_multiply _ _).eqTrans ((qmul_commutative _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ (sample_column _ _ _ _ _ _ _ _).eqSymm
  exact qmul_congr ((basis_matrix_embed _ _ _ _ _ _ _).eqTrans
    (word_change _ _ _ _ _ _ _).eqSymm) (h.wk.impE hi)

#print axioms matrix_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
