import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRealComparison
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianReciprocalSign
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianPositiveRadiusBound
import IPRADerivations.Core.LogicTactics

/-! # Weighted sums of two-sided errors on the real axis

Each term lies within a common tolerance times its nonnegative weight.
The same estimate holds for the sums, and a bound on the weighted
tolerance gives a Euclidean distance bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.KernelNodesWeighted

open_ipra
open RationalSupMetric (numeratorOf)
open GaussianPositiveRadiusBound (positive_self_radius)
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianRationalReciprocal (bound_congr)
open GaussianPositiveRealArithmetic (positive sign positive_congr sign_congr positive_add positive_multiply
  positive_zero subst_positive)
open GaussianRationalHorner (qadd qmul qzero canonical subst_qadd subst_qmul)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalFiniteSum (sum)
open RationalGaussianEmbedding (axis axis_add axis_negative axis_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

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

export GaussianReciprocalSign (sign_negative)

/-- One side: if `a - b ≥ 0` and `b + X - a ≥ 0` then `|a - b| ≤ |X|`. -/
theorem one_side (a b X K L : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hX : Γ ⊢[PRAAx] positive X)
    (hXc : Γ ⊢[PRAAx] canonical X) (hb : Γ ⊢[PRAAx] bounded X K L)
    (hP : Γ ⊢[PRAAx] positive (qsub (qadd b X) a)) (hD : Γ ⊢[PRAAx] positive (qsub a b)) :
    Γ ⊢[PRAAx] bounded (qsub a b) K L := by
  have slack : Γ ⊢[PRAAx] positive (qsub X (qsub a b)) := positive_congr (by ipra_gauss_eq) hP
  have le2 := GaussianRealComparison.order_of_difference_sign X (qsub a b) slack.andE₂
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
  ipra_rcases le_total (numeratorOf (fstT (qsub a b))).neg (numeratorOf (fstT (qsub a b))).pos as hpos | hneg with *
  · exact one_side a b X K L hL hX hXc hb hP (.andI axD hpos)
  · exact GaussianRationalDistanceOrder.distance_symmetric b a K L hL
      (one_side b a X K L hL hX hXc hb hQ
        (.andI (axis_congr rev (axis_negative _ axD))
          (sign_congr ((fst_pair _ _).eqSymm.eqTrans (congrFst rev)) (sign_negative _ hneg))))

/-- A real upper and lower bound give both weighted and numerical norm bounds. -/
theorem from_slacks (w r W b : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (cw : Γ ⊢[PRAAx] canonical w)
    (pr : Γ ⊢[PRAAx] positive r) (cr : Γ ⊢[PRAAx] canonical r)
    (hr : Γ ⊢[PRAAx] bounded r W b)
    (upper : Γ ⊢[PRAAx] positive (qsub r w)) (lower : Γ ⊢[PRAAx] positive (qadd r w)) :
    Γ ⊢[PRAAx] boundBy w r ⋏ bounded w W b := by
  have hp : Γ ⊢[PRAAx] positive (qsub (qadd qzero r) w) :=
    positive_congr (by ipra_gauss_eq) upper
  have hq : Γ ⊢[PRAAx] positive (qsub (qadd w r) qzero) :=
    positive_congr (by ipra_gauss_eq) lower
  have e := GaussianRationalReconstruction.qsub_zero_right w cw
  have guard := relative_distance w qzero r _ _ (RationalArgmin.denominator_positive (fstT r))
    pr cr (positive_self_radius r pr cr).andE₂ hp hq
  exact .andI (.andI pr (bound_congr e (.eqRefl _) (.eqRefl _) guard))
    (bound_congr e (.eqRefl _) (.eqRefl _) (relative_distance w qzero r W b hb pr cr hr hp hq))

#print axioms from_slacks
#print axioms sum_relative
#print axioms relative_scale
#print axioms relative_distance

end LeanProofs.IPRA.Analysis.KernelNodesWeighted
