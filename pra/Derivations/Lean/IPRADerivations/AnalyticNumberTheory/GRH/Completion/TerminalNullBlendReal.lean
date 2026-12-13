import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullBlendGrid

/-! Project a product onto the real coordinate using the real grid value of its retained word. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (horner subst_horner horner_zero horner_succ evaluate canonical_unique
  ofGaussian_canonical)
open RationalGaussianEmbedding (embed_from_representation embed_canonical embed_axis axis_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint point_represents)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial fillingHorizon
  filling_polynomial_length)
open GaussianRationalFiniteProduct (product_zero product_succ product_canonical)
open GaussianRationalTupleExpansion (choiceProduct subst_choiceProduct choice_body_at)
open MinorLift (right subst_right valueBody value_at points)
open GaussianRationalHorner (qmul)
open RationalArithmetic (multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_choice (D B v m Q u : PTm n) :
    Γ ⊢[PRAAx] realInteger (choiceProduct valueBody m Q u (right D B v)) := by
  ipra_induct Q (realInteger_QF _) using [subst_realInteger,subst_choiceProduct,subst_right]
  · exact realInteger_congr (product_zero _ _) realInteger_one
  · ipra_step [ih] using [subst_realInteger,subst_choiceProduct,subst_right]
    refine realInteger_congr (product_succ _ _ _) (realInteger_mul ih ?_)
    exact realInteger_congr ((choice_body_at _ _ _ _ _).eqTrans (value_at _ _ _ _ _))
      (real_evaluation _ _ _ _)

theorem real_word (D B v m Q u : PTm n) :
    Γ ⊢[PRAAx] realInteger (MinorSite.wordValue D (points m Q u) Q B v) :=
  realInteger_congr (MinorLift.values D B v m Q u).eqSymm (real_choice D B v m Q u)

theorem project_word (D B v m Q u a : PTm n) :
    let z := MinorSite.wordValue D (points m Q u) Q B v
    Γ ⊢[PRAAx] fstT (qmul a z) ≐ multiply (fstT a) (fstT z) := by
  intro z
  have e := RationalGaussianEmbedding.canonical_axis_roundtrip z (Γ := Γ)
    (product_canonical _ _ _) (real_word D B v m Q u).andE₂
  exact (congrFst (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) e.eqSymm)).eqTrans
    (RationalGaussianRealPart.real_product _ _)

#print axioms real_choice
#print axioms real_word
#print axioms project_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
