import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermOverlap
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner
import IPRADerivations.Foundations.PowerTactics

/-!
# The change of centre between anchor germs of two different degrees

**What `chartOverlap` asks.** `FinitePolePilotTransfer.chartOverlap New Old e` is the formula

  `∀ v, |v| ≤ 1 → |New(v/8) − Old((4 + v)/8)| ≤ 2^(−e)`:

the chart of the next stage is centred at the point `ζ = 1/2` of the current chart and has the same
scale, and the two tables are compared on the disk `|ζ'| ≤ 1/8` of the new chart, i.e. on
`|ζ − 1/2| ≤ 1/8` of the old one. The new table is read on `|ζ'| ≤ 1/8`, the old one on `|ζ| ≤ 5/8`.

**The anchor family at consecutive stages.** `PoleSumAnchor.anchorFamily κ lam` is
`lam(t,p,x)·anchorGerm κ(x) d(t,p,x)`, `anchorGerm κ d (ζ) = E_d(κζ) = ∑_{j ≤ d} (κζ)^j/j!`,
`d(t,p,x) = ⌊p/5⌋ ∸ 1`. The third component of `PoleSumAnchor.anchorSide` at the stage `t`, for the
demand `k` of the stage `t+1`, is, with `lam' = lam(t+1,k,x)`, `d' = ⌊k/5⌋ ∸ 1`,
`lam = lam(t,D(t,k,x),x)`, `d = ⌊D(t,k,x)/5⌋ ∸ 1` and `e = k + 3 + b`,

  `|lam'·E_{d'}(κ·v/8) − lam·E_d(κ/2 + κ·v/8)| ≤ 2^(−e)`   for `|v| ≤ 1`.

Since `exp(κ/2 + a) = exp(κ/2)·exp(a)`, the constants of consecutive stages must satisfy
`lam' ≈ lam·exp(κ/2)`. With a common degree `K` and the rational `λ = stepConstant κ K = E_K(κ/2)`
the left side is the sum of four differences,

  `lam'·(E_{d'}(a) − E_K(a))`                 at most `Λ·tail'`,
  `(lam' − lam·λ)·E_K(a)`                     at most `|lam' − lam·λ|·3^R`,
  `lam·(λ·E_K(a) − E_K(κ/2 + a))`             at most `Λ·2^(−q)` (`AnchorGermOverlap.anchor_overlap`),
  `lam·(E_K(κ/2 + a) − E_d(κ/2 + a))`         at most `Λ·tail`,

with `a = κ·v/8`, `|lam|, |lam'| ≤ Λ`, `|κ| ≤ R`. So the relation needed between the constants is

  `|lam' − lam·stepConstant κ K| ≤ 2^(−(e+2))/3^R`

(`compat`; it is exact for the constants of `AnchorMixedScalars`), and each of the other three
differences has to be at most `2^(−(e+2))`.

Proved here, as object derivations for free terms:

* `germClose κ K d ρ S E`: `|E_K(κw) − E_d(κw)| ≤ 1/E` on `|w| ≤ ρ/S` (a formula), `close_at`;
* `inner_point_bound`: `|v/8| ≤ 1/8`; `germ_value_cap`: `|E_K(κw)| ≤ 3^R` on `|w| ≤ 10/16`;
* `anchor_mixed_overlap`: **the mixed-degree change of centre.** If `1 ≤ Λ`, `|κ| ≤ R`,
  `|lam'|, |lam| ≤ Λ`, `compat`, the same-degree change of centre
  `chartOverlap (scaledGerm κ K) (anchorGerm κ K) q` with `Λ·2^(e+2) ≤ 2^q`, and the two tails
  `germClose κ K d' 1 8 (Λ·2^(e+2))`, `germClose κ K d 10 16 (Λ·2^(e+2))`, then

      `chartOverlap (lam'·anchorGerm κ d') (lam·anchorGerm κ d) e`;

* `anchor_mixed_overlap_exact`: the same with `lam' = lam·stepConstant κ K` as an equation.

Not proved here: every displayed condition is a hypothesis (a named argument). The tails are
derived from the factorial remainder of the exponential series in `AnchorMixedTail`; the same-degree
change of centre is `AnchorGermOverlap.anchor_overlap` at `K = anchorDegree R q`; constants with
exact compatibility are constructed in `AnchorMixedScalars`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalCoefficientScaling (scaled subst_scaled evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate qadd qmul positive_product subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotTransfer (chartOverlap overlap_at subst_chartOverlap)
open LogDerivGermOverlap (new_point_bound old_point_bound eight_positive)
open AnchorGermTable (anchorGerm subst_anchorGerm anchor_evaluation exponential_cap)
open AnchorGermOverlap (stepConstant scaledGerm subst_stepConstant subst_scaledGerm)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Closeness of two germs of the exponential -/

/-- `|anchorGerm κ K (w) − anchorGerm κ d (w)| ≤ 1/E` at every point of `|w| ≤ ρ/S`. -/
def germClose (κ K d ρ S E : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift ρ) (Syn.shift S) ⟶
    distanceBounded (evaluate (anchorGerm (Syn.shift κ) (Syn.shift K)) (var 0))
      (evaluate (anchorGerm (Syn.shift κ) (Syn.shift d)) (var 0)) one (Syn.shift E))
ipra_subst germClose [Syn.shift_subst,Syn.subst_shift]

theorem close_at (κ K d ρ S E w : PTm n) (h : Γ ⊢[PRAAx] germClose κ K d ρ S E)
    (hw : Γ ⊢[PRAAx] bounded w ρ S) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (anchorGerm κ K) w) (evaluate (anchorGerm κ d) w) one E := by
  ipra_elim h at w with [hw] using [germClose]

/-! ### The points of the two charts -/

/-- `|v/8| ≤ 1/8` for `|v| ≤ 1`. -/
theorem inner_point_bound (v : PTm n) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) one (num 8) :=
  bound_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (bounded_product _ v one (num 8) one one eight_positive (le_refl one)
      (radius_bounded one (num 8) eight_positive) hv)

/-- `|anchorGerm κ K (w)| ≤ 3^R` on `|w| ≤ 10/16`, if `|κ| ≤ R`; uniform in `K`. -/
theorem germ_value_cap (κ K R w : PTm n) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hw : Γ ⊢[PRAAx] bounded w (num 10) (num 16)) :
    Γ ⊢[PRAAx] bounded (evaluate (anchorGerm κ K) w) (pw (num 3) R) one := by
  have h16 : Γ ⊢[PRAAx] le one (num 16) := by ipra_le!
  refine bound_congr (anchor_evaluation κ K w).eqSymm (.eqRefl _) (.eqRefl _)
    (exponential_cap _ R K (bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) h16)
      (le_refl one) ?_ (bounded_product κ w R one (num 10) (num 16) (le_refl one) h16 hκ hw)))
  ipra_le!

/-! ### The four differences -/

/-- Four distances `2^-(e+2)` add to `2^-e`. -/
theorem four_step (a b c f g e : PTm n)
    (h1 : Γ ⊢[PRAAx] distanceBounded a b one (unit (succ (succ e))))
    (h2 : Γ ⊢[PRAAx] distanceBounded b c one (unit (succ (succ e))))
    (h3 : Γ ⊢[PRAAx] distanceBounded c f one (unit (succ (succ e))))
    (h4 : Γ ⊢[PRAAx] distanceBounded f g one (unit (succ (succ e)))) :
    Γ ⊢[PRAAx] distanceBounded a g one (unit e) := by
  have hu := unit_positive (Γ := Γ) (succ (succ e))
  refine bounded_radius_mono _ _ _ _ _ hu (unit_positive _) ?_
    (distance_triangle_same _ _ _ _ _ _ hu (distance_triangle_same _ _ _ _ _ _ hu
      (distance_triangle_same _ _ _ _ _ _ hu h1 h2) h3) h4)
  unfold unit; ipra_le! with [pw_succ two e, pw_succ two (succ e)]

/-- The mixed-degree change of centre at one point `v` of the unit disk. -/
theorem mixed_point (κ K d' d lam' lam Λ R e q v : PTm n)
    (hΛ : Γ ⊢[PRAAx] le one Λ) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hlam' : Γ ⊢[PRAAx] bounded lam' Λ one) (hlam : Γ ⊢[PRAAx] bounded lam Λ one)
    (compat : Γ ⊢[PRAAx] distanceBounded lam' (qmul lam (stepConstant κ K)) one
      (pw (num 3) R*unit (succ (succ e))))
    (ov : Γ ⊢[PRAAx] chartOverlap (scaledGerm κ K) (anchorGerm κ K) q)
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ e))) (unit q))
    (close' : Γ ⊢[PRAAx] germClose κ K d' one (num 8) (Λ*unit (succ (succ e))))
    (close : Γ ⊢[PRAAx] germClose κ K d (num 10) (num 16) (Λ*unit (succ (succ e))))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (scaled (anchorGerm κ d') lam') (qmul (radiusPoint one (num 8)) v))
      (evaluate (scaled (anchorGerm κ d) lam)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  have hE := unit_positive (Γ := Γ) (succ (succ e))
  have hΛE := positive_product _ _ hΛ hE
  have h3 : Γ ⊢[PRAAx] le one (pw (num 3) R) := pw_one_le (by ipra_le!) R
  have h3E := positive_product _ _ h3 hE
  have hX := germ_value_cap κ K R _ hκ (new_point_bound v hv)
  -- `lam'·(E_{d'}(a) − E_K(a))`
  have s1 : Γ ⊢[PRAAx] distanceBounded
      (qmul lam' (evaluate (anchorGerm κ d') (qmul (radiusPoint one (num 8)) v)))
      (qmul lam' (evaluate (anchorGerm κ K) (qmul (radiusPoint one (num 8)) v)))
      one (unit (succ (succ e))) :=
    distance_radius_mono _ _ _ _ _ _ hΛE hE (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
      (distance_mul_left_one hΛE hlam' (distance_symmetric _ _ _ _ hΛE
        (close_at _ _ _ _ _ _ _ close' (inner_point_bound v hv))))
  -- `(lam' − lam·λ)·E_K(a)`
  have s2 : Γ ⊢[PRAAx] distanceBounded
      (qmul lam' (evaluate (anchorGerm κ K) (qmul (radiusPoint one (num 8)) v)))
      (qmul lam (evaluate (scaledGerm κ K) (qmul (radiusPoint one (num 8)) v)))
      one (unit (succ (succ e))) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (le_refl one) h3E) hE
      (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
      (distance_congr (GaussianRationalPowerAlgebra.qmul_commutative _ _)
        (((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
          (GaussianReciprocalHorner.qmul_associative lam (stepConstant κ K) _)).eqTrans
          (qmul_congr (.eqRefl lam) (evaluation_linearity (anchorGerm κ K) (stepConstant κ K) _).eqSymm))
        (.eqRefl _) (.eqRefl _)
        (distance_mul_left (le_refl one) h3E hX compat))
  -- `lam·(λ·E_K(a) − E_K(κ/2 + a))`
  have s3 : Γ ⊢[PRAAx] distanceBounded
      (qmul lam (evaluate (scaledGerm κ K) (qmul (radiusPoint one (num 8)) v)))
      (qmul lam (evaluate (anchorGerm κ K)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      one (unit (succ (succ e))) :=
    distance_radius_mono _ _ _ _ _ _ (unit_positive q) hE
      (le_congr (by ipra_ring) (by ipra_ring) hq)
      (distance_mul_left_one (unit_positive q) hlam (overlap_at _ _ _ v ov hv))
  -- `lam·(E_K(κ/2 + a) − E_d(κ/2 + a))`
  have s4 : Γ ⊢[PRAAx] distanceBounded
      (qmul lam (evaluate (anchorGerm κ K)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      (qmul lam (evaluate (anchorGerm κ d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))))
      one (unit (succ (succ e))) :=
    distance_radius_mono _ _ _ _ _ _ hΛE hE (le_congr (.eqRefl _) (by ipra_ring) (le_refl _))
      (distance_mul_left_one hΛE hlam (close_at _ _ _ _ _ _ _ close (old_point_bound v hv)))
  exact distance_congr (evaluation_linearity _ _ _).eqSymm (evaluation_linearity _ _ _).eqSymm
    (.eqRefl _) (.eqRefl _) (four_step _ _ _ _ _ e s1 s2 s3 s4)

/-! ### The change of centre -/

/-- **The mixed-degree change of centre of the anchor germs.** With `1 ≤ Λ`, `|κ| ≤ R`,
`|lam'|, |lam| ≤ Λ`, `|lam' − lam·E_K(κ/2)| ≤ 2^(−(e+2))/3^R`, the same-degree change of centre at
the degree `K` with error `2^(−q)`, `Λ·2^(e+2) ≤ 2^q`, and the truncations from `K` to `d'` on
`|w| ≤ 1/8` and from `K` to `d` on `|w| ≤ 10/16` at most `2^(−(e+2))/Λ`:
`|lam'·E_{d'}(κ·v/8) − lam·E_d(κ·(4+v)/8)| ≤ 2^(−e)` for `|v| ≤ 1`. -/
theorem anchor_mixed_overlap (κ K d' d lam' lam Λ R e q : PTm n)
    (hΛ : Γ ⊢[PRAAx] le one Λ) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hlam' : Γ ⊢[PRAAx] bounded lam' Λ one) (hlam : Γ ⊢[PRAAx] bounded lam Λ one)
    (compat : Γ ⊢[PRAAx] distanceBounded lam' (qmul lam (stepConstant κ K)) one
      (pw (num 3) R*unit (succ (succ e))))
    (ov : Γ ⊢[PRAAx] chartOverlap (scaledGerm κ K) (anchorGerm κ K) q)
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ e))) (unit q))
    (close' : Γ ⊢[PRAAx] germClose κ K d' one (num 8) (Λ*unit (succ (succ e))))
    (close : Γ ⊢[PRAAx] germClose κ K d (num 10) (num 16) (Λ*unit (succ (succ e)))) :
    Γ ⊢[PRAAx] chartOverlap (scaled (anchorGerm κ d') lam') (scaled (anchorGerm κ d) lam) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hΛ, hκ, hlam', hlam, compat, ov, hq, close', close] using [subst_scaled,
    subst_anchorGerm, subst_bounded, subst_distanceBounded, subst_unit, subst_stepConstant,
    subst_scaledGerm, subst_chartOverlap, subst_germClose, subst_qmul, PTm.subst_num]
  exact mixed_point _ _ _ _ _ _ _ _ _ _ (var 0) hΛ hκ hlam' hlam compat ov hq close' close hv

/-- The mixed-degree change of centre with exactly compatible constants,
`lam' = lam·E_K(κ/2)`. -/
theorem anchor_mixed_overlap_exact (κ K d' d lam' lam Λ R e q : PTm n)
    (hΛ : Γ ⊢[PRAAx] le one Λ) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hlam' : Γ ⊢[PRAAx] bounded lam' Λ one) (hlam : Γ ⊢[PRAAx] bounded lam Λ one)
    (compat : Γ ⊢[PRAAx] lam' ≐ qmul lam (stepConstant κ K))
    (ov : Γ ⊢[PRAAx] chartOverlap (scaledGerm κ K) (anchorGerm κ K) q)
    (hq : Γ ⊢[PRAAx] le (Λ*unit (succ (succ e))) (unit q))
    (close' : Γ ⊢[PRAAx] germClose κ K d' one (num 8) (Λ*unit (succ (succ e))))
    (close : Γ ⊢[PRAAx] germClose κ K d (num 10) (num 16) (Λ*unit (succ (succ e)))) :
    Γ ⊢[PRAAx] chartOverlap (scaled (anchorGerm κ d') lam') (scaled (anchorGerm κ d) lam) e :=
  anchor_mixed_overlap κ K d' d lam' lam Λ R e q hΛ hκ hlam' hlam
    (distance_congr (.eqRefl _) compat (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (positive_product _ _ (pw_one_le (by ipra_le!) R)
        (unit_positive _))))
    ov hq close' close

#print axioms close_at
#print axioms anchor_mixed_overlap
#print axioms anchor_mixed_overlap_exact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorMixedOverlap
