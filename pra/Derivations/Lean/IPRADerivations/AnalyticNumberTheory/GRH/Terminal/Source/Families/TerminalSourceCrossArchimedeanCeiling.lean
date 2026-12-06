import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceCrossCompletionCovolume
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialCeiling

/-! # A computed rational bound for the original paired completion

The common rational archimedean cap is obtained at an independently
chosen clock from the actual signed short-plus-auxiliary exponent.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCrossArchimedeanCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator exponential_ceiling_order exponential_ceiling_distance)
open GaussianNameArithmetic (multiplyF)
open GaussianNameBounds (U)
open GaussianNameEquivalence (cross_refl)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianScalarDeterminant (scalarDet)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalGaussianEmbedding (embed embed_canonical embed_axis subst_embed)
open RationalIntegerNormalization (normalize)
open TerminalCompletionExponential (completionExponent completion_exponential_readback)
open TerminalRowMinorGram (crossGram)
open TerminalSourceCrossCompletionCovolume (source_cross_completion_covolume)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps)
open TerminalSourceShortNorm (stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)
local notation "originalData" => GaussianRealExponentialPositiveRepresentative.originalData

private theorem constant_real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b, Syn.shift, subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (embed_axis _))

/-- Bound the actual cross determinant by a computed positive rational
at any observation precision. The same ceiling is close to the
original combined exponential at independently chosen precision. -/
theorem source_cross_completion_at_computed_ceiling
    (F X X' c b N k r D p t : PTm n) (a e : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hD : Γ ⊢[PRAAx] le one D)
    (left : let y := embed (normalize a D)
      let z := embed (normalize e D)
      Γ ⊢[PRAAx] namedCohortCaps constantF constantF F X c b N k r (U constantF y) y (U constantF z) z)
    (right : let y := embed (normalize a D)
      let z := embed (normalize e D)
      Γ ⊢[PRAAx] namedCohortCaps constantF constantF F X' c b N k r (U constantF y) y (U constantF z) z) :
    let q := normalize (completionExponent k r a e) D
    let cap := embed q
    let numerator := ceilingNumerator constantF (U constantF cap) cap p
    let denominator := ceilingDenominator constantF (U constantF cap) cap p
    let A := stackedRows F X c b N k
    let B := stackedRows F X' c b N k
    Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source numerator denominator ⋏
      (bounded (scalarDet (crossGram unitWeight A B (b*c) k zero) k) numerator denominator ⋏
       distanceBounded (ap2 GaussianSignedRealExponentialOrder.expF t (originalData q))
         (GaussianPositiveRationalLogarithm.fraction numerator denominator) (unit p+two*unit t) (unit t*unit p)) := by
  intro q cap numerator denominator A B
  let y := embed (normalize a D)
  let z := embed (normalize e D)
  let stage := expF constantF
  have hi := exponential_input (Γ := Γ) constantF cap (constant_regular cap)
  have real := constant_real (Γ := Γ) q
  have ceiling := exponential_ceiling_order constantF (U constantF cap) cap p hi real
  have near := exponential_ceiling_distance constantF (U constantF cap) cap p t hi real
  have arch : Γ ⊢[PRAAx] realOrder (multiplyF stage stage) constantF
      (TerminalSourceNamedCompletionCovolume.mixedVolumeData constantF constantF k r (U constantF y) y (U constantF z) z)
      (embed (normalize (ZT.ofNat numerator) denominator)) := by
    have eq := GaussianEulerDecayOrder.fraction_embedding numerator denominator ceiling.andE₁.andE₂
    exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
      (completion_exponential_readback k r D a e hD)
      (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ eq.eqSymm) ceiling.andE₂
  have bound := source_cross_completion_covolume constantF constantF F X X' c b N k r
    (U constantF y) y (U constantF z) z numerator denominator hb hc hr ceiling.andE₁.andE₂
    (exponential_input _ _ (constant_regular y)) (exponential_input _ _ (constant_regular z))
    (constant_real _) (constant_real _) left right arch
  exact .andI ceiling.andE₁ (.andI bound near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceCrossArchimedeanCeiling
