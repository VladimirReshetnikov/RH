import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionRow

/-! A linear combination of product evaluations contracts by interchanging the two bounded sums. -/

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

def projectedReads (L : PTm 2) (T x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (pw (inst1 D x) (inst1 Q x))) ⟶
    embed (inst2 L (var 0) (Syn.shift x)) ≐
      column (samples D Q W Y) (var 0) (Syn.shift T) (Syn.shift x))

theorem projected_sum (T x : PTm n) :
    Γ ⊢[PRAAx] columnFirst (samples D Q W Y) T (pw (inst1 D x) (inst1 Q x)) x ≐
      GaussianRationalFiniteSum.sum (sampleValues D Q W Y) T x := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqSymm.eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_inst1]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at _ _ _ _).eqTrans (sample_row _ _ _ _ _ _)

#print axioms projected_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
