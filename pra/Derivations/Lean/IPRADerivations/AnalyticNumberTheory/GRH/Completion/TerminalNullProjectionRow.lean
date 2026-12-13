import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionColumn

/-! Sum first over marked words for a single evaluation, keeping its weight outside the site product. -/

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

variable (D Q : PTm 1) (W : PTm 2) (Y : PTm 3)

def sampleValues : PTm 2 :=
  qmul W
    (rowProduct Y (inst1 D (var 1)) (inst1 Q (var 1)) (pairT (var 0) (var 1)))

theorem sample_value_at (t x : PTm n) :
    inst2 (sampleValues D Q W Y) t x =
      qmul (inst2 W t x) (rowProduct Y (inst1 D x) (inst1 Q x) (pairT t x)) := by
  simp only [sampleValues,inst2,subst_qmul,subst_rowProduct,subst_inst1,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem sample_row (t x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row (samples D Q W Y) t (pw (inst1 D x) (inst1 Q x)) x ≐
      inst2 (sampleValues D Q W Y) t x := by
  rw [sample_value_at]
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (expansion_total _ _ _ _).eqSymm)
  unfold GaussianRationalTupleExpansion.tupleSum GaussianRationalFubini.row
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_pairT,subst_inst1,GaussianRationalTupleExpansion.subst_tupleData]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (multiply_body_at _ _ _ _).eqSymm)
  rw [samples_at]
  exact qmul_congr (.eqRefl _) (tuple_body_at _ _ _ _ _).eqSymm

#print axioms sample_value_at
#print axioms sample_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
