import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianSignedExponentialRationalReflection
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic

/-! # Exact logarithmic upper bound for the reciprocal exponential ceiling

Any logarithmic upper bound on the ceiling must be at least the
original exponent. Apply this to the harmonic upper bound at each
mesh. Swapping the arguments negates its signed harmonic numerator,
so the only error left is the mesh error. The order envelope removes
that error without increasing the final integer price. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerPowerChartTimeOrder (order_trans)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianHarmonicLogarithmName (sample sample_at)
open GaussianHarmonicLogarithmProduct (mesh mesh_later)
open GaussianNameEquivalence (cross_refl)
open GaussianPositiveRationalLogarithm (source)
open GaussianSignedExponentialRationalReflection (signed_exponential_reflects_rational_order)
open Products (fact)
open RationalGaussianEmbedding (embed subst_embed)
open RationalHarmonicInterval (common_canonical common_value horizon interval)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalValueBounds (upper upper_congr upper_mono_den)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem ceiling_lower_rate (D E : PTm n) (a b : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] under (top D a) (bottom D a) E b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat E*a) (ZT.ofNat D*b) := by
  have cmp := order_trans _ _ _ _ _ _ (ceiling D a) (below _ _ _ _ h)
  exact RationalNormalizedOrder.compare a b D E hd he
    (signed_exponential_reflects_rational_order _ _ cmp)

private theorem reciprocal_interval (D M : PTm n) (a : ZT n)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] upper (interval (bottom D a) (top D a) M) (normalize (-a) D) one M := by
  let A := top D a
  let B := bottom D a
  let L := horizon B A M
  have src := (paid D a hd).andE₁
  have fit : Γ ⊢[PRAAx] le (horizon A B M) L :=
    le_congr (.eqRefl _) (congrMul (.eqRefl M) (add_comm A B)) (le_refl _)
  have cmp := ceiling_lower_rate D (M*fact L) a _ hd
    (Common.one_le_mul _ _ hm (factorial_positive L))
    (under_harmonic src.andE₁ src.andE₂ hm fit)
  refine RationalRepresentedUpper.from_signed _ _ (-(RationalHarmonicInterval.numerator A B M L))
    (-a) (fact L) D one M (factorial_positive L) hd (common_value B A M L)
    (normalize_preserves_value (-a) D hd) ?_
  ipra_zle [RationalRepresentedUpper.left,RationalRepresentedUpper.right,harmonicCap,A,B] zsl cmp

private theorem reciprocal_sample (p D : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] upper (fstT (sample p (bottom D a) (top D a)))
      (fstT (ap2 constantF p (embed (normalize (-a) D)))) one (unit p) := by
  have later := mesh_later (Γ := Γ) p
  have hm := le_trans (unit_positive p) later
  have left : Γ ⊢[PRAAx] fstT (sample p (bottom D a) (top D a)) ≐
      interval (bottom D a) (top D a) (mesh p) :=
    (sample_at (Γ := Γ) p (bottom D a) (top D a)).fstE.eqTrans
      (normalize_fixed_point _ (common_canonical (bottom D a) (top D a) (mesh p)
        (horizon (bottom D a) (top D a) (mesh p))))
  have right : Γ ⊢[PRAAx] fstT (ap2 constantF p (embed (normalize (-a) D))) ≐ normalize (-a) D :=
    (constant_at (Γ := Γ) p (embed (normalize (-a) D))).fstE.eqTrans
      (normalize_fixed_point _ (normalize_well_formed _ _ hd))
  exact upper_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (upper_mono_den hm later (reciprocal_interval D (mesh p) a hd hm))

theorem under_ceiling_reciprocal (D : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] under (bottom D a) (top D a) D (-a) := by
  have src := (paid D a hd).andE₁
  have rev : Γ ⊢[PRAAx] source (bottom D a) (top D a) := .andI src.andE₂ src.andE₁
  refine .andI rev (GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianHarmonicLogarithmName.cross_original _ _ rev)
    (cross_refl _ _ (constant_regular _)) ?_)
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ one
    (GaussianHarmonicLogarithmName.name_regular _ _ rev) (constant_regular _)
  ipra_enter with [hd]
  simpa only [GaussianNamedRealOrderEnvelope.envelope,GaussianHarmonicLogarithmName.subst_data,
    sample,Syn.shift,subst_embed,subst_normalize,subst_bottom,subst_top,ZT.subst_neg,
    one,PTm.subst_succ,PTm.subst_zero] using
    reciprocal_sample (var 0) (Syn.shift D) (a.subst (fun i => var i.succ)) hd

#print axioms ceiling_lower_rate
#print axioms under_ceiling_reciprocal

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
