import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartEvaluation
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Rational.RationalBivariateGaussianEmbedding

/-! Rational readback of both factors of the evaluation defect.
The successive discarded coefficients form one row of the original
multiplication matrix, so its existing column estimates apply. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape evaluation_congr)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement matrix_entry_evaluation
  matrix_coefficient_polynomial)
open GaussianScalarDeterminant (evaluated_lookup)
open RationalBivariateGaussianEmbedding (monic bivariate monic_conjugacy bivariate_conjugacy)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalMonicVandermondeResidual (matrix_specialization_at coefficientRows)
open RationalPolynomialGaussianEmbedding (horner horner_conjugacy coefficients coefficient_lookup)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open private lead_at leadSequence from IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicEvaluationResidual

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleValue (H T m i : PTm n) := bivariate H m scalarZero (entry T i)
def sampleRoot (F T m i : PTm n) := monic F m scalarZero (entry T i)
def leads (F H m : PTm n) := entry (multiplicationMatrix F H m) (slot m zero)
def quotient (F H T m i j : PTm n) := horner (leads F H m) (entry T i) j

ipra_subst sampleValue
ipra_subst sampleRoot
ipra_subst leads
ipra_subst quotient

theorem sample_root (F T m i : PTm n) (hf : Γ ⊢[PRAAx] rowShape F m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (sampleRoot F T m i) ≐ rootError F T m i :=
  (monic_conjugacy F m zero scalarZero (entry T i) hf).eqTrans
    (evaluation_congr (.eqRefl _) (coefficient_lookup T m i hi).eqSymm)

theorem sample_value (H T m i : PTm n) (hh : Γ ⊢[PRAAx] rowShape H m zero) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] embed (sampleValue H T m i) ≐ value H T m i :=
  (bivariate_conjugacy H m zero scalarZero (entry T i) hh).eqTrans
    (evaluation_congr (.eqRefl _) (coefficient_lookup T m i hi).eqSymm)

private theorem discarded (F H m j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (entry (leads F H m) j) ≐
      entry (leadSequence (coefficientRows F m) (coefficientRows H m) m zero zero (embed scalarZero)) j := by
  have hz : Γ ⊢[PRAAx] lt zero m := h.andE₁
  have hr := slot_range m zero hz
  have t := (matrix_lookup (multiplicationMatrix F H m) m m (slot m zero) j hr hj).eqSymm.eqTrans
    (matrix_specialization_at F H m (slot m zero) j h hr hj)
  refine t.eqTrans ((evaluated_lookup _ _ _ _ _ hr hj).eqTrans ?_)
  have e := evaluation_congr
    (matrix_coefficient_polynomial (coefficientRows F m) (coefficientRows H m) m zero zero _ _ hr hj)
    (.eqRefl (embed scalarZero))
  exact e.eqTrans ((matrix_entry_evaluation _ _ _ _ _ _ _ _).eqTrans
    ((evaluation_congr (entry_congr (.eqRefl _) (slot_complement m zero hz)) (.eqRefl _)).eqTrans
      (lead_at _ _ _ _ _ _ _ hj).eqSymm))

theorem quotient_read (F H T m i j : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j m) :
    Γ ⊢[PRAAx] embed (quotient F H T m i j) ≐ correction F H T m i j := by
  unfold correction GaussianMonicEvaluationResidual.quotientValue point samples
  ipra_rw [coefficient_lookup T m i hi]
  refine (horner_conjugacy (leads F H m) (entry T i) m j hj).eqTrans
    (GaussianRationalLinearProduct.horner_ext _ _ _ _ _ ?_ hj)
  ipra_enter [hk] with [h] using [subst_input,subst_leads,GaussianMonicEvaluationResidual.subst_leadSequence]
  exact (coefficient_lookup _ _ _ hk).eqTrans (discarded _ _ _ _ h hk)

#print axioms sample_root
#print axioms sample_value
#print axioms quotient_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
