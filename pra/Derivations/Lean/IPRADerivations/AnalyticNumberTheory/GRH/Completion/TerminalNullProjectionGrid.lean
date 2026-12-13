import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionCell

/-! Compute all the changed site products in a matrix indexed by coordinate word and retained word. -/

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

variable (X E : PTm 1) (Y : PTm 3) (v : PTm 1)

theorem fixed_row_product (D Q t x : PTm n) :
    Γ ⊢[PRAAx] rowProduct (projectedCell X E Y) D Q (pairT (inst1 v x) (pairT t x)) ≐
      rowProduct (qmul Y (fixedFactors (wordFactor X E v))) D Q (pairT t x) := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_sum_body_at,← GaussianRationalFubini.row_sum_body_at]
  refine (row_sum_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_sum_at _ _ _ _).eqSymm)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_body_at,← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (row_entry _ _ _ _).eqSymm)
  exact projected_cell_fixed X E Y v _ _ _ _

def gridSamples (D Q : PTm 1) (W : PTm 2) : PTm 3 :=
  let x := var 2
  qmul (inst2 W (var 0) x) (rowProduct (projectedCell X E Y) (inst1 D x) (inst1 Q x)
    (pairT (var 1) (pairT (var 0) x)))

theorem grid_sample_at (D Q : PTm 1) (W : PTm 2) (t u x : PTm n) :
    inst3 (gridSamples X E Y D Q W) t u x =
      qmul (inst2 W t x) (rowProduct (projectedCell X E Y) (inst1 D x) (inst1 Q x)
        (pairT u (pairT t x))) := by
  simp only [gridSamples,inst3,subst_qmul,subst_rowProduct,subst_pairT,subst_inst1,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]

#print axioms fixed_row_product
#print axioms grid_sample_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
