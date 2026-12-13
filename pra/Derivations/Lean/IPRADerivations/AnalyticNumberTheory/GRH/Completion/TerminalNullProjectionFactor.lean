import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionGrid

/-! Attach an arbitrary source coefficient to each column of the projection matrix. -/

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

theorem grid_column (X E : PTm 1) (Y : PTm 3) (v D Q : PTm 1) (W : PTm 2) (T x : PTm n) :
    Γ ⊢[PRAAx] column (gridSamples X E Y D Q W) (inst1 v x) T x ≐
      GaussianRationalFiniteSum.sum
        (sampleValues D Q W (qmul Y (fixedFactors (wordFactor X E v)))) T x := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ?_
  rw [grid_sample_at,sample_value_at]
  exact qmul_congr (.eqRefl _) (fixed_row_product X E Y v _ _ _ _)

variable (G K : PTm 3) (j : PTm 1)

def gridTimes : PTm 3 :=
  qmul (embed (inst3 K (var 1) (inst1 j (var 2)) (var 2))) G

theorem grid_times_at (t v x : PTm n) :
    inst3 (gridTimes G K j) t v x = qmul (embed (inst3 K v (inst1 j x) x)) (inst3 G t v x) := by
  unfold gridTimes
  rw [inst3,subst_qmul,subst_embed,subst_inst3,subst_inst1,Syn.subst_var,Syn.subst_var]
  rfl

#print axioms grid_column
#print axioms grid_times_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
