import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionNatural
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesWord

/-! The coordinates of the chosen factors form a scalar product for each word of basis indices. -/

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

variable (F : PTm 1) (B : PTm 3)

def coordinateSamples : PTm 3 :=
  let x := sndT (var 2)
  visibleNat (entry (inst3 B (var 0) (var 1) x) (digit (inst1 F x) (fstT (var 2)) (var 0)))

theorem coordinate_sample_at (s j t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (coordinateSamples F B) s j (pairT t x) ≐
      visibleNat (entry (inst3 B s j x) (digit (inst1 F x) t s)) := by
  ipra_eval [coordinateSamples,subst_visibleNat,subst_entry,subst_digit]
  exact visible_congr (entry_congr (congrInst3 B (.eqRefl _) (.eqRefl _) (snd_pair _ _)) (.eqRefl _))

def factorRead (D Q T i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift Q) ⟶
    entry (Syn.shift T) (var 0) ≐
      inst3 B (var 0) (digit (Syn.shift D) (Syn.shift i) (var 0)) (Syn.shift x))

theorem sample_digits (D Q T i t x : PTm n) (h : Γ ⊢[PRAAx] factorRead B D Q T i x) :
    Γ ⊢[PRAAx] visibleNat (wordWeight (inst1 F x) T Q t) ≐
      choiceProduct (coordinateSamples F B) D Q i (pairT t x) := by
  refine (visible_product _ _ _).eqTrans (product_congr_bounded _ _ _ _ _ ?_)
  ipra_enter [hs] using [subst_pairT,subst_inst1,subst_choiceData]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  refine Prf.eqTrans ?_ ((choice_body_at _ _ _ _ _).eqTrans (coordinate_sample_at _ _ _ _ _ _)).eqSymm
  rw [inst2,subst_visibleNat]
  exact visible_congr ((word_weight_at _ _ _ _).eqTrans (entry_congr (h.allOpen.wk.impE hs) (.eqRefl _)))

#print axioms coordinate_sample_at
#print axioms sample_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
