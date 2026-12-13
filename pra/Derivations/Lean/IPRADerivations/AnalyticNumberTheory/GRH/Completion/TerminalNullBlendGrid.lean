import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftPoints
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRealFilling

/-! Real integral filling coefficients stay real integral under evaluation on the interpolation grid. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem real_point (u : PTm n) : Γ ⊢[PRAAx] realInteger (gridPoint u) := by
  have h := ofGaussian_canonical (Γ := Γ) (GaussianRationalFiniteGridIdentity.nativePoint u)
    one (le_refl _)
  have e : Γ ⊢[PRAAx] visibleNat u ≐ gridPoint u :=
    canonical_unique _ _ _ _ (embed_canonical _) h (le_refl one)
      (embed_from_representation _ _ _ (GaussianRationalSyntheticBounds.natCode_represents u))
      (point_represents u)
  exact .andI (GaussianRationalIntegralRows.integral_from_representation _ _ h (point_represents u))
    (axis_congr e (embed_axis _))

theorem real_evaluation (F b d u : PTm n) :
    Γ ⊢[PRAAx] realInteger (evaluate (fillingPolynomial F b d) (gridPoint u)) := by
  unfold evaluate
  ipra_induct_upto (length (fillingPolynomial F b d)) (realInteger_QF _) using
    [subst_realInteger,subst_horner,subst_fillingPolynomial,subst_gridPoint,subst_length]
  · exact realInteger_congr (horner_zero _ _) realInteger_zero
  · ipra_step [ih,hi] using
      [subst_realInteger,subst_horner,subst_fillingPolynomial,subst_gridPoint,subst_length]
    refine realInteger_congr (horner_succ _ _ _) (realInteger_add (realInteger_mul ih
      (real_point _)) (realBuffer_at _ _ _ (realInteger_filling _ _ _) ?_))
    exact Order.le_of_lt_succ (lt_congr (.eqRefl _) (filling_polynomial_length _ _ _) hi)

#print axioms real_point
#print axioms real_evaluation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
