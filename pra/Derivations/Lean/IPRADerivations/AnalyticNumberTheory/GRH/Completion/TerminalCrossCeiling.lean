import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceCrossArchimedeanCeiling
import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.Endpoints.Order.GaussianEulerPowerChartTimeOrder
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! A paired completion may use any upper exponent above the sum
of the selected and auxiliary row exponents. The ceiling is taken
at that larger exponent, so the gain-selected clock is allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCeiling

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator exponential_ceiling_order)
open GaussianNameBounds (U)
open GaussianRationalMetric (bounded)
open GaussianScalarDeterminant (scalarDet)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed embed_canonical embed_axis subst_embed)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalCompletionExponential (completionExponent completion_exponential_readback)
open TerminalRowMinorGram (crossGram)
open TerminalSourceCrossCompletionCovolume (source_cross_completion_covolume)
open TerminalSourceSampledCompletionCovolume (namedCohortCaps)
open TerminalSourceShortNorm (stackedRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (D p : PTm n) (v : ZT n) :=
  let x := embed (normalize v D)
  ceilingNumerator constantF (U constantF x) x p

def denominator (D p : PTm n) (v : ZT n) :=
  let x := embed (normalize v D)
  ceilingDenominator constantF (U constantF x) x p

def caps (F X c b N k r D : PTm n) (a e : ZT n) :=
  let y := embed (normalize a D)
  let z := embed (normalize e D)
  namedCohortCaps constantF constantF F X c b N k r (U constantF y) y (U constantF z) z

def crossed (F X X' c b N k : PTm n) :=
  let A := stackedRows F X c b N k
  let B := stackedRows F X' c b N k
  scalarDet (crossGram (one : PTm 2) A B (b*c) k zero) k

ipra_subst caps [TerminalSourceSampledCompletionCovolume.subst_namedCohortCaps,
  GaussianNameBounds.subst_U,subst_embed,RationalIntegerNormalization.subst_normalize]
ipra_subst crossed [GaussianScalarDeterminant.subst_scalarDet,crossGram,
  GaussianScalarRectangularDeterminant.subst_rectangularProduct,TerminalRowWeightedGram.subst_weightedAdjoint,
  TerminalSourceShortNorm.subst_stackedRows]

private theorem real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b,Syn.shift,subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (embed_axis _))

theorem ordered (D : PTm n) (a v : ZT n) (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] zle a v) :
    Γ ⊢[PRAAx] rationalLE (normalize a D) (normalize v D) := by
  refine RationalValueBounds.order_of_upper_zero (le_refl one)
    (RationalRepresentedUpper.from_signed _ _ _ _ _ _ _ _ hD hD
      (normalize_preserves_value _ _ hD) (normalize_preserves_value _ _ hD) ?_)
  unfold RationalRepresentedUpper.left RationalRepresentedUpper.right
  ipra_zle 𝔞 D*zsl h

theorem bound (F X X' c b N k r D p : PTm n) (a e v : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) v)
    (left : Γ ⊢[PRAAx] caps F X c b N k r D a e)
    (right : Γ ⊢[PRAAx] caps F X' c b N k r D a e) :
    Γ ⊢[PRAAx] bounded (crossed F X X' c b N k) (numerator D p v) (denominator D p v) := by
  let x := embed (normalize v D)
  let y := embed (normalize a D)
  let z := embed (normalize e D)
  have ceil := exponential_ceiling_order (Γ := Γ) constantF (U constantF x) x p
    (exponential_input _ _ (constant_regular x)) (real _)
  have mono := GaussianSignedRealExponentialOrder.original_signed_exponential_order _ _
    (ordered D _ _ hD hv)
  have price := GaussianEulerPowerChartTimeOrder.order_trans _ _ _ _ _ _ mono ceil.andE₂
  have eq := GaussianEulerDecayOrder.fraction_embedding (numerator D p v) _ ceil.andE₁.andE₂
  have arch := GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (completion_exponential_readback k r D a e hD)
    (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ eq.eqSymm) price
  exact source_cross_completion_covolume constantF constantF F X X' c b N k r
    (U constantF y) y (U constantF z) z _ _ hb hc hr ceil.andE₁.andE₂
    (exponential_input _ _ (constant_regular y)) (exponential_input _ _ (constant_regular z))
    (real _) (real _) left right arch

#print axioms ordered
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCrossCeiling
