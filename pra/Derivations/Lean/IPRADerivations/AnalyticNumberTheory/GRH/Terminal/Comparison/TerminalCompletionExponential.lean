import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalStagedShortCovolumeComparison
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! # The exponential of the two completion charges

Multiply the short and auxiliary exponential stages at their literal
multiplicities. The result represents the exponential of the original
signed sum at the same positive denominator.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF scaledF stageData radius)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_equivalent)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_to_diagonal cross_trans)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalHorner (positive_product)
open RationalArithmetic (add add_guard)
open RationalGaussianEmbedding (embed embed_add embed_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalStagedShortCovolumeComparison (short_volume_exponential_readback)
open TerminalWeightedGramNamedCovolume (volumeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "stage" => expF constantF
local notation "originalExp" => GaussianSignedRealExponentialOrder.expF
local notation "originalData" => GaussianRealExponentialPositiveRepresentative.originalData

def completionExponent (k r : PTm n) (a b : ZT n) : ZT n :=
  ZT.ofNat r*a+ZT.ofNat (monus k r)*b

def completionData (k r D : PTm n) (a b : ZT n) : PTm n :=
  let x := embed (normalize a D)
  let y := embed (normalize b D)
  multiplyData stage stage (volumeData r (U constantF x) x) (volumeData (monus k r) (U constantF y) y)

/-- The two actual cohort stages represent the exponential of their
original signed sum, including a possibly empty auxiliary cohort. -/
theorem completion_exponential_readback (k r D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF stage stage) originalExp (completionData k r D a b)
      (originalData (normalize (completionExponent k r a b) D)) := by
  let m := monus k r
  let x := embed (normalize a D)
  let y := embed (normalize b D)
  let s := normalize (ZT.ofNat r*a) D
  let t := normalize (ZT.ofNat m*b) D
  let z := embed (normalize (ZT.ofNat r*a+ZT.ofNat m*b) D)
  let A := volumeData r (U constantF x) x
  let B := volumeData m (U constantF y) y
  let X := originalData s
  let Y := originalData t
  have input (q : PTm n) := exponential_input (Γ := Γ) constantF q (constant_regular q)
  have stageRegular (j q : PTm n) :=
    GaussianRadiusExponentialName.name_regular (Γ := Γ) (scaledF constantF) (radius (succ j) (U constantF q))
      (stageData (succ j) j q)
      (GaussianBoundedIntegerExponentialSample.stage_input constantF _ _ _ _ (input q) (le_succ_self j))
  have directRegular (q : PTm n) := GaussianRadiusExponentialName.name_regular constantF (U constantF q) q (input q)
  have first := short_volume_exponential_readback r D a hD
  have second := short_volume_exponential_readback m D b hD
  have separate := multiply_equivalent stage originalExp stage originalExp A X B Y
    (stageRegular r x) (directRegular (embed s)) (stageRegular m y) (directRegular (embed t))
    (cross_to_diagonal _ _ _ _ first) (cross_to_diagonal _ _ _ _ second)
  have sum := GaussianGammaFoldedApproximantBalance.exponential_product_equivalent constantF constantF constantF
    (U constantF (embed s)) (U constantF (embed t)) (U constantF z) (embed s) (embed t) z
    (input (embed s)) (input (embed t)) (input z) (RationalLogarithmRate.constant_sum D (ZT.ofNat r*a) (ZT.ofNat m*b) hD)
  exact cross_trans _ _ _ _ _ _ separate sum

/-- Transfer a bound on the two original cohort stages to the exponent
used in the full-rank comparison. -/
theorem completion_order_of_exponential_product (f : PR 2) (x k r D : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x)
    (upper : Γ ⊢[PRAAx] realOrder f (multiplyF stage stage) x (completionData k r D a b)) :
    Γ ⊢[PRAAx] realOrder f originalExp x (originalData (normalize (completionExponent k r a b) D)) :=
  GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_refl _ _ hF)
    (completion_exponential_readback k r D a b hD) upper

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionExponential
