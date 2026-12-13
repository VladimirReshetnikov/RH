import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesProjection

/-! Use the coordinate of the complete basis product after the common multiplier as the projection weight. -/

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
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_multiply)
open GaussianRationalFiniteProduct (qprod subst_qprod)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p F S H Q A l : PTm 1)

def projectionWeights : PTm 2 :=
  let x := var 1
  let z := wordBasis (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 Q x) (var 0)
  visibleNat (entry (liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x) z) (inst1 l x))

theorem projection_weight_at (w x : PTm n) :
    inst2 (projectionWeights p F S H Q A l) w x =
      visibleNat (entry (liftMul (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 A x)
        (wordBasis (inst1 p x) (inst1 F x) (inst1 S x) (inst1 H x) (inst1 Q x) w)) (inst1 l x)) := by
  simp only [projectionWeights,inst2,subst_visibleNat,subst_entry,subst_liftMul,subst_wordBasis,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem visible_body_at (f : PTm 2) (w x : PTm n) :
    inst2 (embedBody (natCode f)) w x = visibleNat (inst2 f w x) := by
  simp only [embedBody,visibleNat,inst2,subst_embed,subst_natCode]

#print axioms projection_weight_at
#print axioms visible_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
