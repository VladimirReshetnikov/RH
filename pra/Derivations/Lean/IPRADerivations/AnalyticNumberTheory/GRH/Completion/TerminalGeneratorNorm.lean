import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorStage

/-! Use a common monic solver grid for the corrected determinant.
Each element asks for its own integer-gap clock and a bound on its
sample error. A later shared clock and a larger common error budget
still give the exact norm estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianExactMonicSampleBounds (samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalMetric (bounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open GaussianScalarListedDiagonal (listBody)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingSlackStage (norm_slack_of_approximate_values)
open RationalMonicEmbeddingStageCap (sampleError correctionList)
open RationalMonicExactEmbeddingCap (residualNumerator actual_root_rows polynomial)
open RationalMonicScalarNorm (norm)
open TerminalCrossScalar (shaped)
local notation "dyadic" => GaussianCoefficientNameBounds.unit

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalGeneratorNorm

def mesh (P t : PTm n) := succ P * dyadic t

ipra_subst mesh

theorem large (P t E : PTm n) (e : Γ ⊢[PRAAx] le E P) :
    Γ ⊢[PRAAx] le E (mesh P t) :=
  le_trans (le_trans e (le_succ_self _))
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (succ P) (unit_positive t)))

theorem enough (P t : PTm n) : Γ ⊢[PRAAx] le (dyadic t) (mesh P t) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _))

end TerminalGeneratorNorm

namespace TerminalCorrectedGram.Data

open TerminalGeneratorNorm (mesh)

variable (a : Data n)

def allowanceAt (X U V K J : PTm n) :=
  sampleError a.F X a.degree (sourceRadius (polynomial a.F a.degree))
    (residualNumerator a.F a.degree) (U+K*V) J

def fitsGrid (X U V K J P t : PTm n) :=
  le (a.clock X U V K) t ⋏ le (a.allowanceAt X U V K J) P

def capsAt (X U V K P t : PTm n) :=
  factorsBounded listBody a.degree (sampledValues X a.degree (a.sampleList (mesh P t)))
    (U*dyadic t+K*V) (V*dyadic t)

def normBound (X U V : PTm n) :=
  bounded (embed (norm a.F X a.degree)) (pw U a.degree) (pw V a.degree)

theorem norm_of_grid (X U V K J P t : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree) (shape : Γ ⊢[PRAAx] rowShape X a.degree zero)
    (hv : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (mesh P t)) J)
    (paid : Γ ⊢[PRAAx] a.fitsGrid X U V K J P t) (h : Γ ⊢[PRAAx] a.capsAt X U V K P t) :
    Γ ⊢[PRAAx] a.normBound X U V := by
  let S := mesh P t
  have pay := TerminalGeneratorStage.budget (Γ := Γ) P t
    (denominator (correctionList a.F X a.degree)) (denominator_positive _)
  have hS : Γ ⊢[PRAAx] le one S := le_trans (unit_positive _) pay.andE₁
  exact TerminalGeneratorStage.remove _ _ _ _ t (pw_one_le hv a.degree) paid.andE₁
    (norm_slack_of_approximate_values a.F X a.degree (a.sampleList S)
      (sourceRadius (polynomial a.F a.degree)) (residualNumerator a.F a.degree) S U V J K one t
      (.andI hm (.andI (shaped _ _) shape))
      (samples_length _ _ _) (radius_positive _) hS hv hj (actual_root_rows _ _ _ hm hS) gap h
      (le_trans (mul_le_mul_right (dyadic t) paid.andE₂) pay.andE₂))

#print axioms TerminalGeneratorNorm.large
#print axioms norm_of_grid

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
