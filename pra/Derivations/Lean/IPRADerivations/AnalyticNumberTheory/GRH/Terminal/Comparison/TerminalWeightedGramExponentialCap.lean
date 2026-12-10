import IPRADerivations.Analysis.LinearAlgebra.Gram.WeightedGramNamedCovolume

/-!
# The weighted Gram covolume from exact sample caps

Exact finite column caps imply the named column inequalities, so the
same covolume theorem covers both forms of the original cap.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowWeightedGram (weightedGram)
open TerminalRowGramDiagonal (subst_diagonalValue)
open TerminalRowGramHadamardSchedule (columnCaps subst_columnCaps column_caps_at)
open GaussianScalarDeterminant (scalarDet)
open GaussianRadiusExponentialName (input)
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianGammaCanonicalExponent (constantF)
open GaussianCoefficientNameBounds (unit)
open RationalGaussianEmbedding (subst_embed)
open TerminalWeightedGramNamedCovolume (namedColumnCaps diagonal_constant_at weighted_gram_named_covolume)

export TerminalWeightedGramNamedCovolume (singleData volumeData capAt subst_singleData subst_volumeData subst_capAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every original column is bounded at each literal cap observation. -/
def sampleCaps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n) : Fm PTm n := .all
  (columnCaps w (Syn.shift A) (Syn.shift b) (Syn.shift N) (Syn.shift x)
    (capAt f (var 0) (Syn.shift N) (Syn.shift R) (Syn.shift y)))

ipra_subst sampleCaps [subst_columnCaps, subst_capAt, Syn.subst_shift, Syn.shift_subst]

private theorem sample_caps_at (f : PR 2) (w : PTm 2) (A b N x R y p : PTm n)
    (h : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] columnCaps w A b N x (capAt f p N R y) := by
  ipra_simpa_inst [sampleCaps, subst_columnCaps, subst_capAt] using h.allE p

private theorem named_caps_of_sample_caps (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (h : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) : Γ ⊢[PRAAx] namedColumnCaps f w A b N x R y := by
  unfold namedColumnCaps realOrder
  ipra_enter [hi] with [caps := h] using [subst_sampleCaps]
  ipra_enter with [caps, hi] using [subst_sampleCaps, subst_diagonalValue, subst_embed, subst_singleData]
  exact RationalValueBounds.upper_congr (diagonal_constant_at w (var 1) _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (RationalValueBounds.upper_of_order _ _ (unit (var 1)+unit (var 0)) (unit (var 1)*unit (var 0))
      (column_caps_at w _ _ _ _ _ _ (sample_caps_at f w _ _ _ _ _ _ (var 0) caps) hi))

/-- The original determinant is bounded by the named exponential of the scaled logarithmic cap. -/
theorem weighted_gram_exponential_cap (f : PR 2) (w : PTm 2) (A b N x R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y)
    (hr : Γ ⊢[PRAAx] realSamples (expF f) (singleData N R y))
    (hc : Γ ⊢[PRAAx] sampleCaps f w A b N x R y) :
    Γ ⊢[PRAAx] realOrder constantF (expF f) (scalarDet (weightedGram w A b N x) N) (volumeData N R y) :=
  weighted_gram_named_covolume f w A b N x R y hf hr (named_caps_of_sample_caps f w A b N x R y hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedGramExponentialCap
