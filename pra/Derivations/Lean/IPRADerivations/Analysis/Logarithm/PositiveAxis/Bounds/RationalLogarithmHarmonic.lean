import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate

/-! A harmonic upper bound for a rational logarithm. The input mesh M
is arbitrary. All numerator differences use the same factorial scale
and the error in the logarithm is at most 1/M. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianHarmonicLogarithmName (clock)
open GaussianNameEquivalence (cross_refl)
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_fixed_point normalize_well_formed)
open RationalValueBounds (upper upper_of_radius upper_congr upper_order_right upper_mono_den)
open RationalHarmonicInterval (interval common numerator horizon common_value refinement at_common)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b M L : PTm n}

def harmonicCap (a b M L : PTm n) :=
  ZT.ofNat M * RationalHarmonicInterval.numerator a b M L + ZT.ofNat (fact L)

ipra_subst harmonicCap [RationalHarmonicInterval.subst_numerator,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add,fact]

private theorem refined_le (Q : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one Q)
    (hl : Γ ⊢[PRAAx] le (horizon a b M) L) :
    Γ ⊢[PRAAx] rationalLE (interval a b (Q*M)) (normalize (harmonicCap a b M L) (M*fact L)) := by
  let H := horizon a b (Q*M)
  let z := RationalHarmonicInterval.numerator a b M L
  let y := RationalHarmonicInterval.numerator a b (Q*M) H
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  have cmp := upper_congr (.eqRefl _) (at_common a b M L hl).eqSymm (.eqRefl _) (.eqRefl _)
    (upper_of_radius _ _ _ _ (refinement a b M Q ha hb hm hq))
  have h := RationalRepresentedUpper.to_signed _ _ y z (fact H) (fact L) one M
    (common_value _ _ _ _) (common_value _ _ _ _) cmp
  apply RationalArithmetic.order_of_representations _ _ y _ (fact H) (M*fact L)
    (common_value _ _ _ _) (normalize_preserves_value _ _ hd) (factorial_positive H) hd
  dsimp only [RationalRepresentedUpper.left,RationalRepresentedUpper.right,z] at h
  unfold harmonicCap
  ipra_zle zsl h

private theorem harmonic_sample (p : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (horizon a b M) L) :
    let x := normalize (harmonicCap a b M L) (M*fact L)
    Γ ⊢[PRAAx] upper (fstT (GaussianHarmonicLogarithmName.sample p a b))
      (fstT (ap2 constantF p (embed x))) one (unit p) := by
  intro x
  let Q := GammaEulerConstantName.mesh (clock p)
  have hq := GammaEulerConstantName.mesh_positive (Γ := Γ) (clock p)
  have hunit : Γ ⊢[PRAAx] le (unit p) Q := by
    change Γ ⊢[PRAAx] le (unit p) (num 4 * unit (clock p))
    ipra_rw [GaussianHarmonicLogarithmName.clock_unit p]
    ipra_le 𝔞 (num 4*unit p)*sl GaussianHarmonicLogarithmName.scale_nine + 35*𝔞 (unit p)
  have h := refinement a b Q M ha hb hq hm
  have low := upper_of_radius _ _ _ _ (RationalValueBounds.radius_symmetric _ _ _ _ h)
  have same : Γ ⊢[PRAAx] interval a b (M*Q) ≐ interval a b (Q*M) := by
    ipra_rw [mul_comm M Q] using [RationalHarmonicInterval.subst_interval]
  have u := upper_congr (.eqRefl _) same (.eqRefl _) (.eqRefl _) low
  have h₁ := (GaussianHarmonicLogarithmName.sample_at (Γ := Γ) p a b).fstE
  have h₂ := (constant_at (Γ := Γ) p (embed x)).fstE
  have left : Γ ⊢[PRAAx] fstT (GaussianHarmonicLogarithmName.sample p a b) ≐ interval a b Q :=
    h₁.eqTrans (normalize_fixed_point _ (RationalHarmonicInterval.common_canonical a b Q _))
  have right : Γ ⊢[PRAAx] fstT (ap2 constantF p (embed x)) ≐ x :=
    h₂.eqTrans (normalize_fixed_point _
      (normalize_well_formed _ _ (Common.one_le_mul _ _ hm (factorial_positive L))))
  exact upper_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (upper_mono_den hq hunit (upper_order_right _ _ _ _ _ u (refined_le Q ha hb hm hq hl)))

theorem under_harmonic (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (horizon a b M) L) :
    Γ ⊢[PRAAx] under a b (M*fact L) (harmonicCap a b M L) := by
  have src := Prf.andI ha hb
  refine .andI src (GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianHarmonicLogarithmName.cross_original a b src)
    (cross_refl _ _ (constant_regular _)) ?_)
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ one
    (GaussianHarmonicLogarithmName.name_regular a b src) (constant_regular _)
  ipra_enter with [ha,hb,hm,hl] using [RationalHarmonicInterval.subst_horizon]
  simpa only [GaussianNamedRealOrderEnvelope.envelope,GaussianHarmonicLogarithmName.subst_data,
    GaussianHarmonicLogarithmName.sample,Syn.shift,subst_embed,subst_normalize,subst_harmonicCap,
    PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero,fact,subst_ap1] using harmonic_sample (var 0) ha hb hm hl

def harmonicUpper (a M L : PTm n) :=
  M * monus (S (M*a) (fact L)) (S M (fact L)) + fact L

ipra_subst harmonicUpper [S,fact]

theorem under_nat_harmonic (ha : Γ ⊢[PRAAx] le one a) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*succ a) L) :
    Γ ⊢[PRAAx] under a one (M*fact L) (ZT.ofNat (harmonicUpper a M L)) := by
  have high : Γ ⊢[PRAAx] le (horizon a one M) L := by
    unfold horizon
    exact le_congr (by ipra_ring) (.eqRefl _) hl
  have hd := Common.one_le_mul _ _ hm (factorial_positive (Γ := Γ) L)
  apply under_weaken hd (under_harmonic ha (le_refl one) hm high)
  have h : Γ ⊢[PRAAx] S (M*one) (fact L) ≐ S M (fact L) :=
    congrAp2 (sumF hB) (Common.mul_one_right _) (.eqRefl _)
  dsimp only [harmonicCap,RationalHarmonicInterval.numerator,harmonicUpper]
  have cmp := Common.le_add_monus (Γ := Γ) (S (M*a) (fact L)) (S M (fact L))
  refine zle_of_comb (𝔞 M * sl cmp) ?_ (by znn)
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,sl_def]
  simp only [ZT.toZ,natEq h]
  ipra_simps
  ring

#print axioms under_harmonic
#print axioms under_nat_harmonic

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
