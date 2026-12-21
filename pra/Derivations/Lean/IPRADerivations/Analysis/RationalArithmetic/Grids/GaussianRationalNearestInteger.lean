import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalGridRounding
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder

/-! # Nearest integer from a Gaussian rational

Rounding the real coordinate minimizes squared distance to an integer,
including at a tie. A strict half-unit bound forces uniqueness. A
primitive recursive test decides the existential distance predicate. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger

open_ipra
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed_congr embed_recode)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalIntegerNormalization (integerCode integerCode_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open ComplexLogarithmRemainder (re im normSq eval_re_code eval_im_code)
open GaussianRationalGridRounding (coordinate error half_step box)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric
  (distanceBounded qsub qnormSq qsub_represents qnormSq_represents comparison_of_cleared bounded_difference_iff)
open RationalSignedInteger (normalize_one)
open RationalGaussianEmbedding (embed native embed_from_representation)
open RationalIntegerNormalization (normalize normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rounded (u : ZT n) (D : PTm n) := coordinate u.pos u.neg D (u.pos+u.neg) one
def nearest (z : PTm n) := rounded (re (rawGaussian z)) (rawDen z)

ipra_subst rounded
ipra_subst nearest

theorem half (u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (two*zabs (error u.pos u.neg D (u.pos+u.neg) one)) D := by
  have b : Γ ⊢[PRAAx] box u.pos u.neg D (u.pos+u.neg) := by
    exact .andI (by ipra_le 𝔞 (u.pos+u.neg)*sl hD + 𝔞 u.pos*2)
      (by ipra_le 𝔞 (u.pos+u.neg)*sl hD + 𝔞 u.neg*2)
  exact half_step _ _ _ _ _ hD b

theorem half_residual (u : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (two*zabs (u-ZT.ofNat D*rounded u D)) D := by
  refine le_congr (congrMul (.eqRefl _) ?_) (.eqRefl _) (half u D hD)
  apply zabs_congr
  simp only [error,rounded,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat]
  simp only [ZT.toZ]
  ipra_simps
  ring

theorem exact_of_lt_half (u a : ZT n) (D : PTm n)
    (h : Γ ⊢[PRAAx] lt (two*zabs (u-ZT.ofNat D*a)) D) :
    Γ ⊢[PRAAx] ZT.eq (rounded u D) a :=
  Foundations.NearestMultiple.unique (half_residual u D (le_trans (Common.one_le_succ _) h)) h

theorem exact_integer (u a : ZT n) (D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le (num 4*zabs (u-ZT.ofNat D*a)) D) :
    Γ ⊢[PRAAx] ZT.eq (rounded u D) a :=
  exact_of_lt_half u a D (Order.lt_of_mul_lt_mul_left (c := two) (by ipra_le sl h + sl hD))

private theorem integer_represents (a : ZT n) (D : PTm n) : Γ ⊢[PRAAx]
    GaussianRationalHorner.represents (embed (normalize a one)) (native (ZT.ofNat D*a)) D := by
  apply embed_from_representation
  ipra_lc [RationalArithmetic.represents] 𝔞 D * ZT.toZ_eq (normalize_preserves_value (Γ := Γ) a one (le_refl one))

private theorem real_sub_integer (y : PTm n) (a : ZT n) :
    ZT.toZ Γ (re (GaussianRootAlgebra.sub y (native a))) = ZT.toZ Γ (re y-a) := by
  simp only [native,GaussianRootAlgebra.re_sub,eval_re_code,ZT.toZ_sub]

private theorem norm_sub_integer (y : PTm n) (a : ZT n) : Γ ⊢[PRAAx]
    normSq (GaussianRootAlgebra.sub y (native a)) ≐ zabs (re y-a)*zabs (re y-a)+zabs (im y)*zabs (im y) := by
  refine GaussianCoordinateRadius.native_squared_of_values _ (real_sub_integer y a) ?_
  simp only [native,GaussianRootAlgebra.im_sub,eval_im_code,ZT.toZ_ofNat]
  ipra_simps
  exact sub_zero _

/-- The imaginary contribution is independent of the candidate integer. -/
theorem best_sq (z : PTm n) (a : ZT n) : Γ ⊢[PRAAx] RationalArgmin.rationalLE
    (qnormSq (qsub z (embed (normalize (nearest z) one)))) (qnormSq (qsub z (embed (normalize a one)))) := by
  let D := rawDen z
  let y := rawGaussian z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have hp := Common.one_le_mul D D hD hD
  have repr (b : ZT n) := qnormSq_represents _ _ D hD
    (qsub_represents _ _ _ _ D hD (raw_represents z) (integer_represents b D))
  have h := Foundations.NearestMultiple.best (half_residual (re y) D hD) a
  refine comparison_of_cleared _ _ _ _ _ _ hp hp (repr (nearest z)) (repr a)
    (le_congr (.eqRefl _) (mul_comm _ _) (mul_le_mul_left _ ?_))
  exact le_congr (norm_sub_integer y _).eqSymm (norm_sub_integer y _).eqSymm
    (add_le_add_right _ (Common.mul_le_mul h h))

theorem best (z M B : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) M B) :
    Γ ⊢[PRAAx] distanceBounded z (embed (integerCode (nearest z))) M B :=
  distance_congr (.eqRefl _) (embed_congr (normalize_one _)) (.eqRefl _) (.eqRefl _)
    (RationalArgmin.transitive (best_sq z a) h)

theorem nearest_of_lt_half (z M B : PTm n) (a : ZT n)
    (small : Γ ⊢[PRAAx] lt (two*M) B)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) M B) :
    Γ ⊢[PRAAx] ZT.eq (nearest z) a := by
  let D := rawDen z
  let y := rawGaussian z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  have hB := le_trans (Common.one_le_succ _) small
  have hq := (bounded_difference_iff z _ y _ D M B hD hB (raw_represents z) (integer_represents a D)).iffMp h
  have hc := le_congr (congrMul (.eqRefl _) (zabs_congr (real_sub_integer y _))) (.eqRefl _)
    (GaussianCoordinateRadius.native_coordinates _ _ _ _ hq).andE₁
  apply exact_of_lt_half (re y) a D
  apply Order.lt_of_mul_lt_mul_left (c := B)
  ipra_le 2*sl hc + 𝔞 D*sl small + sl hD

theorem quarter (z : PTm n) (a : ZT n)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) one (num 4)) :
    Γ ⊢[PRAAx] ZT.eq (nearest z) a :=
  nearest_of_lt_half _ _ _ _ (by ipra_le 1) h

def nearInteger (z D : PTm n) := Fm.ex (distanceBounded (Syn.shift z)
  (embed (normalize ⟨fstT (var 0),sndT (var 0)⟩ one)) one (Syn.shift D))

ipra_subst nearInteger [Syn.subst_shift,Syn.shift_subst,ZT.subst]

private theorem embed_integer {x : PTm n} (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] embed (normalize (numeratorOf x) one) ≐ embed x := by
  have e := embed_recode (Γ := Γ) x
  unfold RationalArithmetic.recode at e
  ipra_rw [hx] at e
  exact e

theorem read_integer (z x M B : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (small : Γ ⊢[PRAAx] lt (two*M) B)
    (e : Γ ⊢[PRAAx] distanceBounded z (embed x) M B) :
    Γ ⊢[PRAAx] embed (integerCode (nearest z)) ≐ embed x := by
  have t := nearest_of_lt_half z M B (numeratorOf x) small
    (distance_congr (.eqRefl _) (embed_integer hx).eqSymm (.eqRefl _) (.eqRefl _) e)
  exact (embed_congr ((integerCode_congr t).eqTrans (normalize_one _).eqSymm)).eqTrans (embed_integer hx)

theorem to_integer (z x D : PTm n) (hx : Γ ⊢[PRAAx] denominatorOf x ≐ one)
    (e : Γ ⊢[PRAAx] distanceBounded z (embed x) one D) : Γ ⊢[PRAAx] nearInteger z D := by
  have q := distance_congr (.eqRefl _) (embed_integer hx).eqSymm (.eqRefl _) (.eqRefl _) e
  refine .exI (fstT x) ?_
  simpa [one,ZT.subst,numeratorOf] using q

theorem attained {z D : PTm n} (h : Γ ⊢[PRAAx] nearInteger z D) :
    Γ ⊢[PRAAx] distanceBounded z (embed (normalize (nearest z) one)) one D := by
  unfold nearInteger at h
  ipra_obtain a := h
  exact RationalArgmin.transitive (best_sq _ ⟨fstT (var 0),sndT (var 0)⟩) a

/-- One comparison with the rounded value eliminates the integer quantifier. -/
theorem nearInteger_iff (z D : PTm n) : Γ ⊢[PRAAx] Fm.iff (nearInteger z D)
    (distanceBounded z (embed (integerCode (nearest z))) one D) := by
  refine .iffI ?_ (.impI (to_integer z (integerCode (nearest z)) D (congrSucc (snd_pair _ _)) Prf.hyp0))
  ipra_enter [h]
  exact distance_congr (.eqRefl _) (embed_congr (normalize_one _)) (.eqRefl _) (.eqRefl _) (attained h)

theorem nearInteger_check (z D : PTm n) : Γ ⊢[PRAAx] Fm.iff
    (GaussianRationalMetric.check (qsub z (embed (integerCode (nearest z)))) one D ≐ one)
    (nearInteger z D) :=
  (GaussianRationalMetric.checker_reflection _ _ _).iffTrans (nearInteger_iff z D).iffSymm

@[deprecated_arg hD _hD (since := "2026-12-21")]
theorem round_at (z D : PTm n) (a : ZT n) (_hD : Γ ⊢[PRAAx] le (num 4) D)
    (h : Γ ⊢[PRAAx] distanceBounded z (embed (normalize a one)) one D) :
    Γ ⊢[PRAAx] distanceBounded z (embed (integerCode (nearest z))) one D :=
  best _ _ _ _ h

@[deprecated_arg hD _hD (since := "2026-12-21")]
theorem round_integer (z D : PTm n) (_hD : Γ ⊢[PRAAx] le (num 4) D)
    (h : Γ ⊢[PRAAx] nearInteger z D) :
    Γ ⊢[PRAAx] distanceBounded z (embed (integerCode (nearest z))) one D :=
  (nearInteger_iff z D).iffMp h

theorem closer (x y A D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (e : Γ ⊢[PRAAx] distanceBounded x y A ((A+one)*D))
    (h : Γ ⊢[PRAAx] nearInteger y ((A+one)*D)) :
    Γ ⊢[PRAAx] nearInteger x D := by
  have hr := Common.one_le_mul (A+one) D (le_add_left _ _) hd
  have v := distance_triangle_same _ _ _ _ _ _ hr e ((nearInteger_iff _ _).iffMp h)
  exact to_integer x (integerCode (nearest y)) D (congrSucc (snd_pair _ _))
    (distance_radius_mono _ _ _ _ one _ hr hd (by ipra_le 0) v)

theorem shrink (z d D : PTm n) (hd : Γ ⊢[PRAAx] le one d) (h : Γ ⊢[PRAAx] le d D)
    (w : Γ ⊢[PRAAx] nearInteger z D) : Γ ⊢[PRAAx] nearInteger z d :=
  (nearInteger_iff z d).iffMpr (distance_radius_mono_den hd h ((nearInteger_iff z D).iffMp w))

#print axioms best_sq
#print axioms nearest_of_lt_half
#print axioms nearInteger_check
#print axioms quarter
#print axioms round_integer

end LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger
