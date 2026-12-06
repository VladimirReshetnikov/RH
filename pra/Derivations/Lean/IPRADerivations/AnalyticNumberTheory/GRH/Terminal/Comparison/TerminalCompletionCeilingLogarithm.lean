import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianExponentialCeilingLogarithm
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.GaussianHarmonicLogarithmPower
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScaleOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceCrossArchimedeanCeiling

/-! # Logarithmic payment for the computed cross-completion ceiling

The ceiling is formed from the original signed short and auxiliary
charges. A dyadic payment controls its original logarithm. The same
bound applies after raising the literal positive ratio to the power
used in the norm comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingLogarithm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDelayedExponentialLogSource (compactFloor subst_compactFloor)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianExponentialCeilingLogarithm
  (exponential_ceiling_logarithm_distance subst_ceilingNumerator subst_ceilingDenominator)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameBounds (U subst_U)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans)
open GaussianNamedExponentialCeiling (ceilingNumerator ceilingDenominator exponential_ceiling_order)
open GaussianNamedInverseRate (rateNumerator rateDenominator denominator_positive)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianNamedRealOrderEnvelope (order_from_envelope)
open GaussianPositiveRationalLogarithm (logF source)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianRationalHorner (positive_product)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_congr)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalValueBounds (upper upper_of_radius upper_congr upper_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "logData" => GaussianPositiveRationalLogarithm.data
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def capRadius (D : PTm n) (a : ZT n) : PTm n := U constantF (embed (normalize a D))

def ceilingLogCost (D : PTm n) (a : ZT n) : PTm n := compactFloor (capRadius D a)*two+num 4

ipra_subst capRadius [subst_U, RationalGaussianEmbedding.subst_embed, RationalIntegerNormalization.subst_normalize]
ipra_subst ceilingLogCost [subst_compactFloor, subst_capRadius]

private theorem constant_real (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  refine .allI ?_
  let b := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) b
  simpa only [b, Syn.shift, RationalGaussianEmbedding.subst_embed] using
    Prf.andI (GaussianRationalHorner.canonical_congr read (RationalGaussianEmbedding.embed_canonical _))
      (RationalGaussianEmbedding.axis_congr read.eqSymm (RationalGaussianEmbedding.embed_axis _))

private theorem constant_scalar (t D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] fstT (ap2 constantF t (embed (normalize a D))) ≐ normalize a D :=
  (congrFst (constant_at _ _)).eqTrans ((fst_pair _ _).eqTrans
    (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ hD)))

private theorem normalize_add_payment (D E : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] add (normalize a D) (fraction E D) ≐ normalize (a+ZT.ofNat E) D := by
  have h := RationalRepresentations.represents_add _ _ _ _ _ _
    (normalize_preserves_value a D hD) (fraction_represents E D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D*D) D (RationalArithmetic.add_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hD) h
    (normalize_preserves_value (a+ZT.ofNat E) D hD) (positive_product _ _ hD hD) hD
  apply ZT.derive
  simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem paid_ceiling_logarithm_at (D E p t : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D a*D) (E*unit p)) :
    let x := embed (normalize a D)
    let R := capRadius D a
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] upper (fstT (ap2 logF t (logData Uc Vc)))
      (fstT (ap2 constantF t (embed (normalize (a+ZT.ofNat E) D)))) two (unit t) := by
  intro x R Uc Vc
  let b := normalize a D
  let s := fstT (ap2 logF t (logData Uc Vc))
  let M := ceilingLogCost D a
  let A := rateNumerator M (unit p) t t
  let B := rateDenominator (unit p) t t
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have near := exponential_ceiling_logarithm_distance constantF R x p t t hx (constant_real b)
  have hB := denominator_positive _ t t (unit_positive (Γ := Γ) p)
  have projected := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ A B hB
    (distance_symmetric _ _ _ _ hB near))
  have plain : Γ ⊢[PRAAx] upper s b A B :=
    upper_congr (.eqRefl _) (constant_scalar t D a hD) (.eqRefl _) (.eqRefl _) projected
  have budget : Γ ⊢[PRAAx] le (A*(D*unit t)) ((E*unit t+two*D)*B) := by
    dsimp only [A, B, rateNumerator, rateDenominator]
    ipra_le (𝔞(unit t)*𝔞(unit t)*𝔞(unit t))*sl hPay
  have upper := upper_mono _ _ _ _ _ _ hB plain budget
  have moved := GaussianNamedRationalCeiling.upper_after_adding_fraction s b E D two (unit t) hD upper
  exact upper_congr (.eqRefl _)
    ((normalize_add_payment D E a hD).eqTrans (constant_scalar t D (a+ZT.ofNat E) hD).eqSymm)
    (.eqRefl _) (.eqRefl _) moved

/-- The original logarithm of the actual ceiling is at most the
original signed exponent plus the paid rational amount. -/
theorem paid_ceiling_logarithm_order (D E p : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D a*D) (E*unit p)) :
    let x := embed (normalize a D)
    let R := capRadius D a
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] source Uc Vc ⋏
      realOrder logF constantF (logData Uc Vc) (embed (normalize (a+ZT.ofNat E) D)) := by
  intro x R Uc Vc
  have hx := GaussianGammaFiniteApproximantName.exponential_input (Γ := Γ) constantF x (constant_regular x)
  have hs := (exponential_ceiling_order constantF R x p hx (constant_real (normalize a D))).andE₁
  refine .andI hs (order_from_envelope _ _ _ _ two (GaussianPositiveRationalLogarithm.name_regular _ _ hs)
    (constant_regular _) (.allI ?_))
  let Δ := Γ.map Fm.shift
  let d := Syn.shift D
  let e := Syn.shift E
  let P := Syn.shift p
  let v := a.subst (fun i => var i.succ)
  have budget : Δ ⊢[PRAAx] le (ceilingLogCost d v*d) (e*unit P) := by
    simpa only [Δ, d, e, P, v, Fm.shift, Syn.shift, subst_le, PTm.subst_mul, subst_unit, subst_ceilingLogCost]
      using hPay.shift
  simpa only [Δ, d, e, P, v, x, R, Uc, Vc, Syn.shift, subst_capRadius, subst_ceilingNumerator,
    subst_ceilingDenominator, GaussianPositiveRationalLogarithm.subst_data, RationalGaussianEmbedding.subst_embed,
    RationalIntegerNormalization.subst_normalize, ZT.subst_add, ZT.subst_ofNat, PTm.subst_succ, PTm.subst_zero]
    using paid_ceiling_logarithm_at d e P (var 0) v (Order.shift_one_le hD) budget

private theorem normalize_natural_product (S D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (fraction S one) (normalize a D) ≐ normalize (ZT.ofNat S*a) D := by
  have h := RationalRepresentations.represents_multiply _ _ _ _ _ _
    (fraction_represents S one (le_refl one)) (normalize_preserves_value a D hD)
  apply RationalFiniteSum.canonical_equal _ _ _ _ (one*D) D (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hD) h
    (normalize_preserves_value (ZT.ofNat S*a) D hD) (positive_product _ _ (le_refl one) hD) hD
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem natural_constant_product (S D : PTm n) (a : ZT n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNaturalScaleProductName.productF constantF) constantF
      (GaussianNaturalScaleProductName.productData constantF S (embed (normalize a D)))
      (embed (normalize (ZT.ofNat S*a) D)) := by
  let x := embed (normalize a D)
  let s := GaussianRationalNaturalScale.naturalPoint S
  have first := GaussianExponentialConstantPowers.constant_product (Γ := Γ) s x
  have scalar : Γ ⊢[PRAAx] embed (fraction S one) ≐ s :=
    GaussianEulerDecayOrder.fraction_embedding S one (le_refl one)
  have read := (GaussianRationalSyntheticDivision.qmul_congr scalar.eqSymm (.eqRefl x)).eqTrans
    ((RationalGaussianEmbedding.embed_multiply (fraction S one) (normalize a D)).eqSymm.eqTrans
      (embed_congr (normalize_natural_product S D a hD)))
  exact cross_trans _ _ _ _ _ _ first (GaussianExponentialConstantPowers.constant_cross_congr _ _ read)

/-- Multiplying the bound by the exponent of the literal archimedean
factor preserves the exact original positive-rational logarithm. -/
theorem rational_logarithm_power_order (Uc Vc S D : PTm n) (a : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] source Uc Vc)
    (h : Γ ⊢[PRAAx] realOrder logF constantF (logData Uc Vc) (embed (normalize a D))) :
    Γ ⊢[PRAAx] realOrder logF constantF (logData (pw Uc S) (pw Vc S)) (embed (normalize (ZT.ofNat S*a) D)) := by
  let F := GaussianHarmonicLogarithmName.nameF
  let x := logData Uc Vc
  let y := GaussianHarmonicLogarithmName.data Uc Vc
  let v := GaussianRationalNaturalScale.naturalPoint S
  let z := embed (normalize a D)
  have hg := GaussianHarmonicLogarithmPower.original_input Uc Vc hs
  have hx := GaussianPositiveRationalLogarithm.name_regular Uc Vc hs
  have hv := constant_regular (Γ := Γ) v
  have harmonic := GaussianHarmonicLogarithmName.cross_original Uc Vc hs
  have matching := GaussianGammaAdjacentCutoff.multiply_cross constantF constantF logF F v v x y hv hv hx hg.andE₁
    (cross_refl _ _ hv) harmonic
  have product := GaussianNaturalScaleProductName.scale_product_cross F S S (GaussianHarmonicLogarithmPower.radius Uc Vc) y
    hg (le_refl S)
  have left := cross_trans _ _ _ _ _ _ (GaussianHarmonicLogarithmPower.original_logarithm_power Uc Vc S hs) product
  have middle := GaussianNamedNaturalScaleOrder.preserve_order logF constantF S x z hx (constant_regular z) h
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_trans _ _ _ _ _ _ left (GaussianNameEquivalence.cross_symm _ _ _ _ matching))
    (natural_constant_product S D a hD) middle

/-- The powered rational factor uses the ceiling of the original
completed short and auxiliary exponent at its unchanged signed scale. -/
theorem paid_completion_archimedean_logarithm (k r S D E p : PTm n) (a e : ZT n)
    (hD : Γ ⊢[PRAAx] le one D)
    (hPay : Γ ⊢[PRAAx] le (ceilingLogCost D (TerminalCompletionExponential.completionExponent k r a e)*D) (E*unit p)) :
    let v := TerminalCompletionExponential.completionExponent k r a e
    let x := embed (normalize v D)
    let R := capRadius D v
    let Uc := ceilingNumerator constantF R x p
    let Vc := ceilingDenominator constantF R x p
    Γ ⊢[PRAAx] source Uc Vc ⋏
      realOrder logF constantF (logData (pw Uc S) (pw Vc S)) (embed (normalize (ZT.ofNat S*(v+ZT.ofNat E)) D)) := by
  intro v x R Uc Vc
  have h := paid_ceiling_logarithm_order D E p v hD hPay
  exact .andI h.andE₁ (rational_logarithm_power_order Uc Vc S D (v+ZT.ofNat E) hD h.andE₁ h.andE₂)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCompletionCeilingLogarithm
