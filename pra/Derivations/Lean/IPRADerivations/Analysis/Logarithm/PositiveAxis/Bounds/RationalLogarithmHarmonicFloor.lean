import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmHarmonic

/-! # A harmonic lower bound without mesh loss

For a ≤ b the coarse harmonic interval is an upper bound for log(a/b).
Every refinement decreases this signed sum. The reciprocal comparison
therefore incurs no error at the original mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 760000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open Products (fact)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianHarmonicLogarithmName (clock)
open GaussianNameEquivalence (cross_refl)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (embed subst_embed)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalNormalForm (normalize_fixed_point)
open RationalValueBounds (upper upper_of_radius upper_congr upper_order_right upper_mono_den)
open RationalHarmonicInterval (interval common horizon common_value refinement at_common)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b M L : PTm n}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem descending_refinement {Q : PTm n} (ha : Γ ⊢[PRAAx] le one a)
    (hab : Γ ⊢[PRAAx] le a b) (hm : Γ ⊢[PRAAx] le one M) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] rationalLE (interval a b (Q*M)) (interval a b M) := by
  let H := Q*horizon a b M
  let F := fact H
  have low : Γ ⊢[PRAAx] le (horizon a b M) H :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hq)
  have high : Γ ⊢[PRAAx] le (horizon a b (Q*M)) H :=
    le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (le_refl _)
  have price := (GammaEulerMesh.synchronous_cleared (M*a) (M*b) Q H
    (Common.one_le_mul _ _ hm ha) (mul_le_mul_left M hab) hq
    (mul_le_mul_left Q (RationalHarmonicInterval.right_horizon a b M))).andE₁
  have e (i : PTm n) : Γ ⊢[PRAAx] S (Q*M*i) F ≐ S (Q*(M*i)) F :=
    congrAp2 (sumF hB) (mul_assoc _ _ _) (.eqRefl _)
  apply rationalLE_congr (at_common _ _ _ _ high) (at_common _ _ _ _ low)
  apply RationalArithmetic.order_of_representations _ _ _ _ F F
    (common_value _ _ _ _) (common_value _ _ _ _) (factorial_positive _) (factorial_positive _)
  refine zle_of_comb (𝔞 F*sl price) ?_ (by znn)
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,sl_def]
  simp only [RationalHarmonicInterval.numerator,ZT.toZ]
  ipra_simps
  rw [natEq (e a),natEq (e b)]
  ring

private theorem descending_sample (p : PTm n) (ha : Γ ⊢[PRAAx] le one a)
    (hab : Γ ⊢[PRAAx] le a b) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (horizon a b M) L) :
    Γ ⊢[PRAAx] upper (fstT (GaussianHarmonicLogarithmName.sample p a b))
      (fstT (ap2 constantF p (embed (common a b M L)))) one (unit p) := by
  let Q := GammaEulerConstantName.mesh (clock p)
  have hq := GammaEulerConstantName.mesh_positive (Γ := Γ) (clock p)
  have hunit : Γ ⊢[PRAAx] le (unit p) Q := by
    change Γ ⊢[PRAAx] le (unit p) (num 4 * unit (clock p))
    ipra_rw [GaussianHarmonicLogarithmName.clock_unit p]
    ipra_le 𝔞 (num 4*unit p)*sl GaussianHarmonicLogarithmName.scale_nine + 35*𝔞 (unit p)
  have h := refinement a b Q M ha (le_trans ha hab) hq hm
  have low := upper_of_radius _ _ _ _ (RationalValueBounds.radius_symmetric _ _ _ _ h)
  have same : Γ ⊢[PRAAx] interval a b (M*Q) ≐ interval a b (Q*M) := by
    ipra_rw [mul_comm M Q] using [RationalHarmonicInterval.subst_interval]
  have u := upper_congr (.eqRefl _) same (.eqRefl _) (.eqRefl _) low
  have left := (GaussianHarmonicLogarithmName.sample_at (Γ := Γ) p a b).fstE.eqTrans
    (normalize_fixed_point _ (RationalHarmonicInterval.common_canonical a b Q _))
  have right := (constant_at (Γ := Γ) p (embed (common a b M L))).fstE.eqTrans
    ((normalize_fixed_point _ (RationalHarmonicInterval.common_canonical a b M L)).eqTrans
      (at_common a b M L hl))
  exact upper_congr left.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (upper_mono_den hq hunit (upper_order_right _ _ _ _ _ u
      (descending_refinement ha hab hm hq)))

theorem under_descending_harmonic (ha : Γ ⊢[PRAAx] le one a)
    (hab : Γ ⊢[PRAAx] le a b) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (horizon a b M) L) :
    Γ ⊢[PRAAx] under a b (fact L) (RationalHarmonicInterval.numerator a b M L) := by
  have src := Prf.andI ha (le_trans ha hab)
  refine .andI src (GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (GaussianHarmonicLogarithmName.cross_original a b src)
    (cross_refl _ _ (constant_regular _)) ?_)
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ one
    (GaussianHarmonicLogarithmName.name_regular a b src) (constant_regular _)
  ipra_enter with [ha,hab,hm,hl] using [RationalHarmonicInterval.subst_horizon]
  simpa only [GaussianNamedRealOrderEnvelope.envelope,GaussianHarmonicLogarithmName.subst_data,
    GaussianHarmonicLogarithmName.sample,Syn.shift,subst_embed,subst_normalize,common,
    RationalHarmonicInterval.subst_numerator,fact,subst_ap1] using descending_sample (var 0) ha hab hm hl

theorem under_reciprocal_harmonic (ha : Γ ⊢[PRAAx] le one a) (hm : Γ ⊢[PRAAx] le one M)
    (hl : Γ ⊢[PRAAx] le (M*succ a) L) :
    Γ ⊢[PRAAx] under one a (fact L) (-ZT.ofNat (monus (S (M*a) (fact L)) (S M (fact L)))) := by
  have high : Γ ⊢[PRAAx] le (horizon one a M) L := le_congr (by unfold horizon; ipra_ring) (.eqRefl _) hl
  have inc := LeanProofs.IPRA.AnalyticNumberTheory.SumReindex.sum_le_bound (Γ := Γ) (x := fact L) hB
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left M ha))
  have step := congrAp2 (Γ := Γ) (sumF hB) (Common.mul_one_right M) (.eqRefl (fact L))
  refine under_congr (factorial_positive L) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
    (under_descending_harmonic (le_refl one) ha hm high)
  apply ZT.derive
  simp only [ZT.toZ_neg,ZT.toZ_ofNat]
  simp only [RationalHarmonicInterval.numerator,ZT.toZ,S]
  rw [natEq step,natEq (eq_add_of_le inc)]
  ipra_simps
  ring

#print axioms descending_refinement
#print axioms under_descending_harmonic
#print axioms under_reciprocal_harmonic

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
