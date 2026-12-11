import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianSchedule
import IPRADerivations.Analysis.Gamma.HalfInteger.SquareRoots.GaussianGammaHalfSqrtBrackets
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithm
import IPRADerivations.Core.BinderTactics

/-! The ordinary logarithm of the actual positive pi name used by the theta kernel. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaPiLog

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction)
open GaussianGammaHalfSqrtBrackets (fraction_first_represents)
open GaussianPositiveCompactInputDecoding renaming source → compactSource
open GaussianRationalHorner (canonical canonical_congr ofGaussian_canonical)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (axis_congr embed_axis)
open TwistThetaGaussianSchedule (piNumerator piDenominator pi_guard pi_sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev piF : PR 2 := GaussianGammaHalfPiName.nameF
def piCap : PTm n := GaussianNameBounds.U piF zero
abbrev logF : PR 2 := GaussianNamedPositiveLogarithm.nameF piF
def logData : PTm n := GaussianNamedPositiveLogarithm.data zero one
def logCap : PTm n := GaussianCompactLogarithmBounds.radius one piCap

ipra_subst piCap
ipra_subst logData
ipra_subst logCap

/-- The unreduced original pi chart gives a positive input at every logarithm query. -/
theorem pi_compact_sample (p : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 piF p zero) ⋏ compactSource (ap2 piF p zero) one piCap := by
  let A := piNumerator p
  let D := piDenominator p
  let q := ap2 piF p zero
  have hp := pi_guard (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D := hp.andE₁
  have qRead : Γ ⊢[PRAAx] q ≐ GaussianPositiveRationalLogarithm.fraction A D :=
    GaussianGammaHalfPiName.sample_at p zero
  have can := canonical_congr (pi_sample_at (Γ := Γ) p zero) (ofGaussian_canonical _ _ hD)
  have qr := GaussianRationalHorner.scalar_congr (congrFst qRead).eqSymm (.eqRefl _) (.eqRefl _)
    (fraction_first_represents A D hD)
  have DLe := le_trans (le_congr (one_mul D) (.eqRefl _) (mul_le_mul_right D Common.one_le_two)) hp.andE₂
  have compare : Γ ⊢[PRAAx] rationalLE (fraction one one) (fstT q) :=
    GaussianRationalMetric.comparison_of_cleared _ _ _ _ one D (le_refl one) hD
      (GaussianEuclideanDistanceName.fraction_represents one one (le_refl one)) qr
      (le_congr (Common.mul_one_right D).eqSymm (Common.mul_one_right A).eqSymm DLe)
  have onAxis := axis_congr ((GaussianEulerDecayOrder.fraction_embedding A D hD).eqTrans qRead.eqSymm) (embed_axis _)
  have cap := GaussianNameBounds.sample_bound (Γ := Γ) piF zero p (GaussianGammaHalfPiName.name_regular zero)
  exact .andI can (.andI onAxis (.andI (le_refl one)
    (.andI (RationalValueBounds.upper_of_order _ _ zero one compare) cap)))

theorem pi_source : Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source piF zero one piCap := by
  unfold GaussianNamedPositiveLogarithm.source
  ipra_split!
  · exact GaussianGammaHalfPiName.name_regular zero
  · exact le_refl one
  · ipra_enter using [GaussianNamedPositiveLogarithm.admissible]
    exact pi_compact_sample (var 0)

theorem log_input : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input logF logCap logData :=
  GaussianNamedPositiveLogarithm.exponential_input piF zero one piCap pi_source

#print axioms log_input

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGammaPiLog
