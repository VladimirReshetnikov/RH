import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionWeights

/-! Each projected sum is an exact weighted sum of scalar products over the same basis words. -/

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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst factorRead [LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',
  subst_digit,subst_entry,subst_inst3]

variable (p F S H Q A l : PTm 1)
variable (D : PTm 1) (B : PTm 3)

theorem visible_column (T i x : PTm n)
    (h : Γ ⊢[PRAAx] factorRead B (inst1 D x) (inst1 Q x) T i x) :
    Γ ⊢[PRAAx] visibleNat (projectedSum (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x)
      (inst1 Q x) (inst1 A x) T (inst1 l x)) ≐
      column (samples D Q (projectionWeights p F S H Q A l) (coordinateSamples F B))
        i (pw (inst1 F x) (inst1 Q x)) x := by
  refine (visible_sum _ _ _).eqTrans (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [_hw] with [h] using [subst_pairT,subst_projectData,subst_inst1,subst_factorRead]
  rw [visible_body_at,← GaussianRationalFubini.column_body_at]
  refine (visible_congr (projected_term_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((visible_mul _ _).eqTrans (Prf.eqTrans ?_ (column_entry _ _ _ _).eqSymm))
  rw [samples_at,projection_weight_at]
  refine (qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) ?_)
  exact sample_digits _ _ _ _ _ _ _ _ h

#print axioms visible_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
