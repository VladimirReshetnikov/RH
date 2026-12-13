import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeEstimate

/-! Index scalar product evaluations by an independent projection variable. The signed change factors stay fixed across evaluations. -/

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

def fixedFactors (A : PTm 3) : PTm 3 :=
  inst3 A (var 0) (var 1) (sndT (var 2))

theorem fixed_at (A : PTm 3) (s j t x : PTm n) :
    Γ ⊢[PRAAx] inst3 (fixedFactors A) s j (pairT t x) ≐ inst3 A s j x := by
  ipra_eval [fixedFactors]
  exact congrInst3 A (.eqRefl _) (.eqRefl _) (snd_pair _ _)

theorem fixed_choice (A : PTm 3) (D Q i t x : PTm n) :
    Γ ⊢[PRAAx] choiceProduct (fixedFactors A) D Q i (pairT t x) ≐ choiceProduct A D Q i x := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hs] using [subst_choiceData,subst_pairT]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (choice_body_at _ _ _ _ _).eqTrans ((fixed_at _ _ _ _ _).eqTrans
    (choice_body_at _ _ _ _ _).eqSymm)

variable (D Q : PTm 1) (W : PTm 2) (Y : PTm 3)

def samples : PTm 3 :=
  qmul (inst2 W (var 0) (var 2))
    (choiceProduct Y (inst1 D (var 2)) (inst1 Q (var 2)) (var 1) (pairT (var 0) (var 2)))

theorem samples_at (t i x : PTm n) :
    inst3 (samples D Q W Y) t i x =
      qmul (inst2 W t x) (choiceProduct Y (inst1 D x) (inst1 Q x) i (pairT t x)) := by
  simp only [samples,inst3,subst_qmul,subst_choiceProduct,subst_inst2,subst_inst1,subst_pairT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,
    Matrix.tail_cons]

#print axioms fixed_at
#print axioms fixed_choice
#print axioms samples_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
