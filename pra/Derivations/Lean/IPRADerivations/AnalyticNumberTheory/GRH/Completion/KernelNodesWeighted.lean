import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartRecentringCoefficients

/-!
# A weighted finite sum-distance lemma on the real axis

For real Gaussian rationals `a, b`, a nonnegative real weight `w` and a nonnegative real `ε`, write

  `relative a b w ε`:   `a ≤ b + ε w`  and  `b ≤ a + ε w`,   i.e.  `|a - b| ≤ ε w`,

stated as the positivity (`GaussianPositiveRealArithmetic.positive`: on the real axis and
nonnegative) of the two slacks `b + ε w - a` and `a + ε w - b`.

Proved here, as object derivations for free terms:

* `sum_relative` (the weighted version of `GaussianRationalRiemannRefinement.sum_distance`): if
  `relative (f_i) (g_i) (u_i) ε` for every `i < N`, then
  `relative (∑_{i<N} f_i) (∑_{i<N} g_i) (∑_{i<N} u_i) ε`: a sum of differences is bounded by the
  sum of the weights times the uniform relative error;
* `relative_scale`: `relative a b w ε` and `μ ≥ 0` give `relative (a μ) (b μ) (w μ) ε`;
* `relative_distance`: `relative a b w ε` with `X = ε w` nonnegative real and `|X| ≤ K/L` gives the
  Euclidean distance bound `distanceBounded a b K L`, i.e. `|a - b| ≤ K/L`.

The last step splits on the sign of `a - b`: in either case `|a - b| ≤ X` follows from one slack
and the identity `X = (a - b) + (b + X - a)`, and `GaussianPositiveAxisBound.bounded_iff_scalar_le`
converts the real order on the nonnegative axis into the norm bound.

Not proved here: nothing beyond the displayed hypotheses of each theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesWeighted

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianPositiveRealArithmetic (positive sign positive_congr sign_congr positive_add positive_multiply
  positive_zero subst_positive)
open GaussianRationalHorner (qadd qmul qzero canonical subst_qadd subst_qmul qadd_canonical qmul_canonical
  qadd_represents canonical_unique represents_congr positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical qsub_represents subst_qsub)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr rescale_to)
open GaussianRationalFiniteSum (sum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open RationalGaussianEmbedding (axis axis_add axis_negative axis_congr)
open ChartRecentringCoefficients (qsub_mul_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### The relative bound -/

/-- `|a - b| ≤ ε w` on the real axis: `b + ε w - a ≥ 0` and `a + ε w - b ≥ 0`. -/
def relative (a b w ε : PTm n) : Fm PTm n :=
  positive (qsub (qadd b (qmul ε w)) a) ⋏ positive (qsub (qadd a (qmul ε w)) b)
ipra_subst relative [subst_positive,subst_qsub,subst_qadd,subst_qmul]

theorem relative_congr {a a' b b' w w' ε ε' : PTm n} (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b')
    (hw : Γ ⊢[PRAAx] w ≐ w') (he : Γ ⊢[PRAAx] ε ≐ ε') (h : Γ ⊢[PRAAx] relative a b w ε) :
    Γ ⊢[PRAAx] relative a' b' w' ε' :=
  .andI (positive_congr (qsub_congr (qadd_congr hb (qmul_congr he hw)) ha) h.andE₁)
    (positive_congr (qsub_congr (qadd_congr ha (qmul_congr he hw)) hb) h.andE₂)

/-- The slack of a sum is the sum of the slacks. -/
theorem slack_add (a a' b b' w w' ε : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qadd b b') (qmul ε (qadd w w'))) (qadd a a') ≐
      qadd (qsub (qadd b (qmul ε w)) a) (qsub (qadd b' (qmul ε w')) a') := by ipra_gauss_eq

theorem relative_add (a a' b b' w w' ε : PTm n) (h : Γ ⊢[PRAAx] relative a b w ε)
    (h' : Γ ⊢[PRAAx] relative a' b' w' ε) :
    Γ ⊢[PRAAx] relative (qadd a a') (qadd b b') (qadd w w') ε :=
  .andI (positive_congr (slack_add a a' b b' w w' ε).eqSymm (positive_add _ _ h.andE₁ h'.andE₁))
    (positive_congr (slack_add b b' a a' w w' ε).eqSymm (positive_add _ _ h.andE₂ h'.andE₂))

theorem relative_zero (ε : PTm n) : Γ ⊢[PRAAx] relative qzero qzero qzero ε := by
  have e : Γ ⊢[PRAAx] qsub (qadd qzero (qmul ε qzero)) qzero ≐ qzero := by ipra_gauss_eq
  exact .andI (positive_congr e.eqSymm positive_zero) (positive_congr e.eqSymm positive_zero)

/-! ### Scaling by a nonnegative factor -/

/-- `(b + ε w - a) μ = b μ + ε (w μ) - a μ`. -/
theorem slack_scale (a b w ε μ : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd (qmul b μ) (qmul ε (qmul w μ))) (qmul a μ) ≐ qmul (qsub (qadd b (qmul ε w)) a) μ := by
  ipra_gauss_eq

theorem relative_scale (a b w ε μ : PTm n) (h : Γ ⊢[PRAAx] relative a b w ε) (hμ : Γ ⊢[PRAAx] positive μ) :
    Γ ⊢[PRAAx] relative (qmul a μ) (qmul b μ) (qmul w μ) ε :=
  .andI (positive_congr (slack_scale a b w ε μ).eqSymm (positive_multiply _ _ h.andE₁ hμ))
    (positive_congr (slack_scale b a w ε μ).eqSymm (positive_multiply _ _ h.andE₂ hμ))

/-! ### The weighted sum -/

/-- `relative (f_i) (g_i) (u_i) ε` for every `i < N`. -/
def termsRelative (f g u : PTm 2) (N x y z ε : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ relative (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
    (inst2 u (var 0) (Syn.shift z)) (Syn.shift ε))
ipra_subst termsRelative [Syn.subst_shift,Syn.shift_subst]

def sumLaw (f g u : PTm 2) (N x y z ε k : PTm n) : Fm PTm n := le k N ⟶
  relative (sum f k x) (sum g k y) (sum u k z) ε
ipra_subst sumLaw

theorem relative_at (f g u : PTm 2) (N x y z ε i : PTm n) (h : Γ ⊢[PRAAx] termsRelative f g u N x y z ε)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] relative (inst2 f i x) (inst2 g i y) (inst2 u i z) ε := by
  ipra_elim h at i with [hi] using [termsRelative]

/-- The weighted finite sum-distance lemma: `|∑ f_i - ∑ g_i| ≤ ε ∑ u_i` from
`|f_i - g_i| ≤ ε u_i` for every `i < N` (all on the real axis). -/
theorem sum_relative (f g u : PTm 2) (N x y z ε : PTm n) (h : Γ ⊢[PRAAx] termsRelative f g u N x y z ε) :
    Γ ⊢[PRAAx] relative (sum f N x) (sum g N y) (sum u N z) ε := by
  have hs : Γ.map Fm.shift ⊢[PRAAx] termsRelative f g u (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift z)
      (Syn.shift ε) := by
    simpa [Fm.shift,Syn.shift] using h.shift
  have all : Γ ⊢[PRAAx] .all (sumLaw f g u (Syn.shift N) (Syn.shift x) (Syn.shift y) (Syn.shift z) (Syn.shift ε)
      (var 0)) := by
    ipra_qfind (by simp [sumLaw,relative,positive,axis,RationalArgmin.rationalEq,sign,Fm.QF,le_QF]) [subst_sumLaw]
    · exact .impI (relative_congr (GaussianRationalFiniteSum.sum_zero f x).eqSymm
        (GaussianRationalFiniteSum.sum_zero g y).eqSymm (GaussianRationalFiniteSum.sum_zero u z).eqSymm (.eqRefl _)
        (relative_zero _))
    · exact .impI (relative_congr (GaussianRationalFiniteSum.sum_succ f _ _).eqSymm
        (GaussianRationalFiniteSum.sum_succ g _ _).eqSymm (GaussianRationalFiniteSum.sum_succ u _ _).eqSymm
        (.eqRefl _) (relative_add _ _ _ _ _ _ _ (.impE Prf.hyp1 (le_trans (le_succ_self _) Prf.hyp0))
          (relative_at f g u _ _ _ _ _ _ hs.wk.wk Prf.hyp0)))
  ipra_elim all at N with [le_refl N] using [sumLaw]

/-! ### From the real order to the norm -/

/-- `X = (a - b) + (b + X - a)` for canonical `X`. -/
theorem split (a b X : PTm n) (hXc : Γ ⊢[PRAAx] canonical X) :
    Γ ⊢[PRAAx] X ≐ qadd (qsub a b) (qsub (qadd b X) a) := by ipra_gauss_eq with [hXc]

/-- `X - (b + X - a) = a - b`. -/
theorem difference (a b X : PTm n) : Γ ⊢[PRAAx] qsub X (qsub (qadd b X) a) ≐ qsub a b := by ipra_gauss_eq

theorem split_from_representations (a b X A B U E : PTm n) (_hE : Γ ⊢[PRAAx] le one E)
    (_ha : Γ ⊢[PRAAx] GaussianRationalHorner.represents a A E)
    (_hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents b B E)
    (_hX : Γ ⊢[PRAAx] GaussianRationalHorner.represents X U E) (hXc : Γ ⊢[PRAAx] canonical X) :
    Γ ⊢[PRAAx] X ≐ qadd (qsub a b) (qsub (qadd b X) a) :=
  split a b X hXc

theorem difference_from_representations (a b X A B U E : PTm n) (_hE : Γ ⊢[PRAAx] le one E)
    (_ha : Γ ⊢[PRAAx] GaussianRationalHorner.represents a A E)
    (_hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents b B E)
    (_hX : Γ ⊢[PRAAx] GaussianRationalHorner.represents X U E) :
    Γ ⊢[PRAAx] qsub X (qsub (qadd b X) a) ≐ qsub a b :=
  difference a b X

/-- The negative of a rational with nonpositive numerator has nonnegative numerator. -/
theorem sign_negative (c : PTm n) (h : Γ ⊢[PRAAx] le (numeratorOf c).pos (numeratorOf c).neg) :
    Γ ⊢[PRAAx] sign (RationalArithmetic.negative c) := by
  have r := RationalArithmetic.negative_value (Γ := Γ) c
  have e := natEq (eq_add_of_le h)
  have r' : Γ ⊢[PRAAx] RationalArithmetic.represents (RationalArithmetic.negative c)
      (ZT.ofNat (monus (numeratorOf c).neg (numeratorOf c).pos)) (denominatorOf c) := by
    apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (.eqRefl _) r
    apply ZT.derive
    simp only [ZT.toZ_neg,ZT.toZ_ofNat]
    simp only [ZT.toZ]
    ipra_simps
    linear_combination e
  exact GaussianRationalL1.nonnegative_of_representation _ _ _ (RationalArgmin.denominator_positive c) r'

/-- One side: if `a - b ≥ 0` and `b + X - a ≥ 0` then `|a - b| ≤ |X|`. -/
theorem one_side (a b X K L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hX : Γ ⊢[PRAAx] positive X)
    (hXc : Γ ⊢[PRAAx] canonical X) (hb : Γ ⊢[PRAAx] bounded X K L)
    (hP : Γ ⊢[PRAAx] positive (qsub (qadd b X) a)) (hD : Γ ⊢[PRAAx] positive (qsub a b)) :
    Γ ⊢[PRAAx] bounded (qsub a b) K L := by
  have real := (congrFst (split a b X hXc)).eqTrans (RationalGaussianRealPart.real_add (qsub a b) (qsub (qadd b X) a))
  have le2 := RationalArgmin.rationalLE_congr (.eqRefl _) real.eqSymm
    (GaussianPositiveExponentialProduct.scalar_le_add (fstT (qsub a b)) (fstT (qsub (qadd b X) a))
      (qsub_canonical a b).andE₂.andE₁ hP.andE₂)
  exact (GaussianPositiveAxisBound.bounded_iff_scalar_le (qsub a b) K L (qsub_canonical a b) hD hL).iffMpr
    (RationalArgmin.transitive le2 ((GaussianPositiveAxisBound.bounded_iff_scalar_le X K L hXc hX hL).iffMp hb))

/-- From the two real slacks to the Euclidean distance: `b + X - a ≥ 0`, `a + X - b ≥ 0`,
`X ≥ 0` and `|X| ≤ K/L` give `|a - b| ≤ K/L`. -/
theorem relative_distance (a b X K L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hX : Γ ⊢[PRAAx] positive X)
    (hXc : Γ ⊢[PRAAx] canonical X) (hb : Γ ⊢[PRAAx] bounded X K L)
    (hP : Γ ⊢[PRAAx] positive (qsub (qadd b X) a)) (hQ : Γ ⊢[PRAAx] positive (qsub (qadd a X) b)) :
    Γ ⊢[PRAAx] distanceBounded a b K L := by
  have axD : Γ ⊢[PRAAx] axis (qsub a b) :=
    axis_congr (difference a b X) (axis_add _ _ hX.andE₁ (axis_negative _ hP.andE₁))
  have rev : Γ ⊢[PRAAx] qnegative (qsub a b) ≐ qsub b a := GaussianRationalDistanceOrder.reversed_difference a b
  refine .orE (le_total (numeratorOf (fstT (qsub a b))).neg (numeratorOf (fstT (qsub a b))).pos) ?_ ?_
  · exact one_side a b X K L hL.wk hX.wk hXc.wk hb.wk hP.wk (.andI axD.wk Prf.hyp0)
  · exact GaussianRationalDistanceOrder.distance_symmetric b a K L hL.wk
      (one_side b a X K L hL.wk hX.wk hXc.wk hb.wk hQ.wk
        (.andI (axis_congr rev.wk (axis_negative _ axD.wk))
          (sign_congr ((fst_pair _ _).eqSymm.eqTrans (congrFst rev.wk)) (sign_negative _ Prf.hyp0))))

#print axioms sum_relative
#print axioms relative_scale
#print axioms relative_distance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelNodesWeighted
