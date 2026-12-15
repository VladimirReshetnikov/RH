import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalCompletionNormHeight
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithmScale
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! # Separate the archimedean and finite-place norm logarithms

The actual product-formula ratio uses one numerator and denominator.
Its original logarithm is the sum of the logarithms of its two literal
factors, without any floating-point or denominator approximation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionHeightLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (numeratorProduct denominatorProduct powerCaps)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameArithmetic (addF addData add_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianNamedPositiveLogarithmScale (exact_rational_axis sum_axis)
open GaussianPositiveRationalLogarithm (source logF expF expData fraction radius exponential_input exponential_fraction
  exponential_regular)
open GaussianRationalHorner (qmul canonical_unique ofGaussian_canonical ofGaussian_represents qmul_canonical qmul_represents
  represents_congr positive_product)
open GaussianCoefficientNameBounds (unit unit_positive)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open RationalValueBounds (upper_congr upper_mono upper_two_errors_same)
open TerminalCompletionNormHeight (normHeightNumerator normHeightDenominator completionHeightDifference height_budget_of_full_rank_norm)
open TerminalLongFormBudget (heightBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data

/-- The two original rational logarithms add to the original logarithm
of the literal product. -/
theorem rational_logarithm_product (a b c d : PTm n)
    (ha : Γ ⊢[PRAAx] source a b) (hc : Γ ⊢[PRAAx] source c d) :
    Γ ⊢[PRAAx] crossEquivalent logF (addF logF logF) (logData (a*c) (b*d)) (addData (logData a b) (logData c d)) :=
  RationalLogarithmRate.rational_logarithm_product a b c d ha hc

/-- Split the full-rank comparison's actual logarithm into the root
product and the computed finite-place product. -/
theorem completion_height_logarithm_split (T C S m U V : PTm n)
    (arch : Γ ⊢[PRAAx] source (pw U S) (pw V S))
    (finite : Γ ⊢[PRAAx] source (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C)) :
    Γ ⊢[PRAAx] crossEquivalent logF (addF logF logF)
      (logData (normHeightNumerator T C S m U) (normHeightDenominator T C S m V))
      (addData (logData (pw U S) (pw V S))
        (logData (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))) :=
  rational_logarithm_product _ _ _ _ arch finite

/-- Use an upper bound for the sum of the two named logarithms at a
common signed scale. The existing height producer receives the actual
single logarithm at a paid numerical query. -/
theorem height_budget_of_full_rank_logarithm_sum
    (F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hs : Γ ⊢[PRAAx] le one S) (hv : Γ ⊢[PRAAx] le one V)
    (hD : Γ ⊢[PRAAx] le one D)
    (rank : Γ ⊢[PRAAx] GaussianRationalRankNullityCriterion.rank
      (RationalMonicScalarNorm.embeddedMatrix F G m) m m ≐ m)
    (coverage : Γ ⊢[PRAAx] lt
      (RationalSupMetric.denominatorOf (RationalScalarPowerGaussianEmbedding.power (RationalMonicScalarNorm.norm F G m) S)) C)
    (places : Γ ⊢[PRAAx] RationalMonicFiniteHeight.primeCertificates F G T W C S m)
    (roots : Γ ⊢[PRAAx] GaussianCharacteristicDeterminantProduct.rootProductBounds (RationalMonicScalarNorm.embeddedMatrix F G m) m U V K)
    (arch : Γ ⊢[PRAAx] source (pw U S) (pw V S))
    (finite : Γ ⊢[PRAAx] source (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))
    (payRead : Γ ⊢[PRAAx] le (two*D) (E*unit p))
    (pay : Γ ⊢[PRAAx] le (D+E*unit p) (((m*S)*err)*unit p))
    (h : let q := normalize (ZT.ofNat (m*S)*completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx) D
      Γ ⊢[PRAAx] realOrder (addF logF logF) constantF
        (addData (logData (pw U S) (pw V S))
          (logData (numeratorProduct (powerCaps T C m) C) (denominatorProduct (powerCaps T C m) C))) (embed q)) :
    Γ ⊢[PRAAx] heightBudget N level levelNumerator r v H loss vp vm gp gm idx err := by
  let q := normalize (ZT.ofNat (m*S)*completionHeightDifference N level levelNumerator r v H loss vp vm gp gm idx) D
  have bound := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (completion_height_logarithm_split T C S m U V arch finite) (cross_refl _ _ (constant_regular (embed q))) h
  have read := (congrFst (constant_at (Γ := Γ) p (embed q))).eqTrans
    ((fst_pair _ _).eqTrans (RationalNormalForm.normalize_fixed_point q (RationalNormalForm.normalize_well_formed _ _ hD)))
  have sampled := upper_two_errors_same (unit_positive p)
    (upper_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p bound))
  exact height_budget_of_full_rank_norm F G T W C S m U V K p D N level levelNumerator r v H loss vp vm gp gm idx E err
    hm hs hv hD rank coverage places roots pay
    (upper_mono _ _ _ _ _ _ (unit_positive p) sampled payRead)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionHeightLogarithm
