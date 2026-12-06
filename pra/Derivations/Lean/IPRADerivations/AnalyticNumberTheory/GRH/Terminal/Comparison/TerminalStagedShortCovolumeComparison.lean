import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalNamedCovolumeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortExponent

/-! # Exact short-form stage at the terminal scale

The Hadamard bound uses the actual integer-scaled exponential of the
per-column exponent. At a common rational scale, read that same stage
as the exponential of the cleared total exponent, then use the short
budget in the terminal comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStagedShortCovolumeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (scaledF stageData radius)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianNameBounds (U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm)
open GaussianNamedPositiveExponentialOrder (realOrder)
open GaussianRationalHorner (canonical_unique represents_congr)
open GaussianRationalNaturalScale (natScale natScale_canonical natScale_represents)
open GaussianSignedRealExponentialOrder (original_signed_exponential_order)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation native)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open TerminalNamedCovolumeComparison (shortExponent longExponent)
open TerminalSignedComparison (upperVolume lowerVolume)
open TerminalSourceShortCovolume (sourceIntermediateCaps)
open TerminalSourceShortExponent (final intermediate lossCost source_covolume_of_cleared_loss)
open TerminalSourceShortNorm (stackedRows)
open GaussianScalarDeterminant (scalarDet)
open TerminalRowWeightedGram (weightedGram)
open TerminalWeightedGramNamedCovolume (volumeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "originalExp" => GaussianSignedRealExponentialOrder.expF
local notation "originalData" => GaussianRealExponentialPositiveRepresentative.originalData
local notation "stageExp" => GaussianBoundedIntegerExponentialStages.expF

private theorem scale_signed (k D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] natScale k (embed (normalize a D)) ≐ embed (normalize (ZT.ofNat k*a) D) := by
  let b := ZT.ofNat k*a
  let x := embed (normalize a D)
  let y := embed (normalize b D)
  have nativeScale : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.scale k (native a)) (native b) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [b, native, GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
        ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code,
        ZT.toZ_mul, ZT.toZ_ofNat]; ipra_simps; ring
  have hx := embed_from_representation (normalize a D) a D (normalize_preserves_value a D hD)
  have hy := embed_from_representation (normalize b D) b D (normalize_preserves_value b D hD)
  exact canonical_unique (natScale k x) y (native b) D (natScale_canonical _ _) (embed_canonical _) hD
    (represents_congr (.eqRefl _) nativeScale (.eqRefl _) (natScale_represents k x (native a) D hD hx)) hy

private theorem scale_constant_stage (k D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let x := embed (normalize a D)
    let y := embed (normalize (ZT.ofNat k*a) D)
    Γ ⊢[PRAAx] crossEquivalent (scaledF constantF) constantF (stageData (succ k) k x) y := by
  intro x y
  have source := exponential_input (Γ := Γ) constantF x (constant_regular x)
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (GaussianNamedNaturalScale.name_regular constantF (succ k) k (U constantF x) x
      source (le_succ_self k)) (constant_regular y)
  refine .allI ?_
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  let i := Syn.shift k
  let E := succ i
  let d := Syn.shift D
  let z := a.subst (fun j => var j.succ)
  let X := embed (normalize z d)
  let Y := embed (normalize (ZT.ofNat i*z) d)
  have den : Δ ⊢[PRAAx] le one d := Order.shift_one_le hD
  have step : Δ ⊢[PRAAx] ap2 (scaledF constantF) p (stageData E i X) ≐ ap2 constantF p Y :=
    (GaussianNamedNaturalScale.sample_at constantF p E i X).eqTrans
      ((GaussianRationalNaturalScale.natScale_congr (.eqRefl _) (constant_at _ _)).eqTrans
        ((scale_signed i d z den).eqTrans (constant_at _ _).eqSymm))
  simpa only [GaussianNameConjugation.pointwiseEqual, x, y, Syn.shift,
    scaledF, stageData, GaussianNamedNaturalScale.subst_data, RationalGaussianEmbedding.subst_embed,
    RationalIntegerNormalization.subst_normalize, ZT.subst_mul, ZT.subst_ofNat,
    PTm.subst_succ, Δ, p, E, i, d, z, X, Y] using step

/-- Read the existing exact Hadamard exponential at the sum of the
original per-column exponents. -/
theorem short_volume_exponential_readback (r D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    let x := embed (normalize a D)
    Γ ⊢[PRAAx] crossEquivalent (stageExp constantF) originalExp
      (volumeData r (U constantF x) x) (originalData (normalize (ZT.ofNat r*a) D)) := by
  intro x
  let y := embed (normalize (ZT.ofNat r*a) D)
  let R := U constantF x
  have small := exponential_input (Γ := Γ) constantF x (constant_regular x)
  have large := GaussianNamedNaturalScale.exponential_input constantF (succ r) r R x small (le_succ_self r)
  exact GaussianExponentialRadiusIndependence.independent_radii_proper (scaledF constantF) constantF
    (radius (succ r) R) (U constantF y) (stageData (succ r) r x) y
    large (exponential_input constantF y (constant_regular y)) (scale_constant_stage r D a hD)

private theorem scale_order (D : PTm n) (a b : ZT n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] zle a b) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (normalize a D) (normalize b D) := by
  apply RationalArithmetic.order_of_representations _ _ a b D D
    (normalize_preserves_value a D hD) (normalize_preserves_value b D hD) hD hD
  exact PolynomialBisection.zle_congr (by simp only [ZT.toZ_mul]; ring)
    (by simp only [ZT.toZ_mul]; ring) (PolynomialBisection.zle_scale D h)

/-- Read a staged Hadamard bound at a cleared exponent that also includes
the short-form rounding allowance. -/
theorem short_volume_order_of_stage (f : PR 2) (x D r : PTm n) (a b : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat r*a) b)
    (upper : let q := embed (normalize a D)
      Γ ⊢[PRAAx] realOrder f (stageExp constantF) x (volumeData r (U constantF q) q)) :
    Γ ⊢[PRAAx] realOrder f originalExp x (originalData (normalize b D)) := by
  let q := embed (normalize a D)
  let c := normalize (ZT.ofNat r*a) D
  have exactUpper : Γ ⊢[PRAAx] realOrder f originalExp x (originalData c) :=
    GaussianNamedRealOrderTransport.transport f f (stageExp constantF) originalExp
      x x (volumeData r (U constantF q) q) (originalData c)
      (cross_refl _ _ hf) (short_volume_exponential_readback r D a hD) upper
  exact order_trans f originalExp originalExp x _ _ exactUpper
    (original_signed_exponential_order c (normalize b D) (scale_order D (ZT.ofNat r*a) b hD budget))

/-- Use the original class-summed Weyl observations and integral
filling rows to obtain a bound on their exact squared covolume. -/
theorem short_volume_order_of_class_caps
    (F X c b N r D H loss t s gp gm eu : PTm n)
    (main remainder gain err bNum projection lossNum : ZT n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hD : Γ ⊢[PRAAx] le one D)
    (hLoss : Γ ⊢[PRAAx] zle (lossCost err bNum projection) lossNum)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat r*final main remainder gain err bNum lossNum)
      (shortExponent r H loss t s gp gm eu))
    (caps : let q := embed (normalize (intermediate main remainder gain err projection) D)
      Γ ⊢[PRAAx] sourceIntermediateCaps constantF F X c b N r (U constantF q) q) :
    let det := scalarDet (weightedGram (one : PTm 2) (stackedRows F X c b N r) (b*c) r zero) r
    Γ ⊢[PRAAx] realOrder constantF originalExp det (originalData (normalize (shortExponent r H loss t s gp gm eu) D)) := by
  intro det
  have stage := source_covolume_of_cleared_loss F X c b N r D main remainder gain err bNum projection lossNum
    hb hc hD hLoss caps
  exact short_volume_order_of_stage constantF det D r _ _ hD (constant_regular det) budget stage.andE₂.andE₂

/-- Feed the exact staged short-form upper bound into the original
terminal rows when the lower bound concerns the same named scalar. -/
theorem terminal_volumes_of_staged_short_covolume
    (f : PR 2) (x D r v H loss t s gp gm eu el : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN f x)
    (budget : Γ ⊢[PRAAx] zle (ZT.ofNat r*a) (shortExponent r H loss t s gp gm eu))
    (lower : Γ ⊢[PRAAx] realOrder originalExp f
      (originalData (normalize (longExponent r v H loss gp gm el) D)) x)
    (upper : let q := embed (normalize a D)
      Γ ⊢[PRAAx] realOrder f (stageExp constantF) x (volumeData r (U constantF q) q)) :
    let b := shortExponent r H loss t s gp gm eu
    Γ ⊢[PRAAx] upperVolume r H loss t s b.pos b.neg gp gm eu ⋏
      lowerVolume r v H loss b.pos b.neg gp gm el :=
  TerminalNamedCovolumeComparison.terminal_volumes_of_named_covolume f x D r v H loss t s gp gm eu el hD lower
    (short_volume_order_of_stage f x D r a _ hD hf budget upper)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStagedShortCovolumeComparison
