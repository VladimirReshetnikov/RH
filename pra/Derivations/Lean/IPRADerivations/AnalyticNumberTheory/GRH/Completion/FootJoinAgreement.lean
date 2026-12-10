import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FinitePolePilotDisk
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermTruncation

/-!
# The agreement on the inner disk as a distance: monotonicity, symmetry, triangle, congruence

Notation of `FinitePolePilotDisk`: `innerAgreement F C p` is
`|F(u/8) − C(u/8)| ≤ 2^-p` for every Gaussian rational `u` with `|u| ≤ 1` (`F`, `C` coefficient
lists, `evaluate` the polynomial evaluator; no length is asked).

## Results (arbitrary terms, arbitrary context)

* `inner_mono`: **`innerAgreement F C p` and `p' ≤ p` give `innerAgreement F C p'`**;
* `inner_symm`: `innerAgreement F C p` gives `innerAgreement C F p`;
* `inner_trans`: `innerAgreement F G (p+1)` and `innerAgreement G H (p+1)` give
  `innerAgreement F H p`;
* `inner_bridge`: `innerAgreement F' F (p+2)`, `innerAgreement F C (p+1)`,
  `innerAgreement C C' (p+2)` give `innerAgreement F' C' p` (the form of a change of the two
  charts at the cost of one bit);
* `inner_congr`: the three arguments may be replaced by equal terms (equations between the
  coefficient lists and between the precisions);
* `valuesEqual New Old`: `New(ζ) ≐ Old(ζ)` at every `ζ`; `inner_of_values`: it gives
  `innerAgreement New Old p` for every `p`; `inner_values`: `innerAgreement F C p` with both charts
  replaced by charts with the same values.

Not proved here: nothing is assumed. The statements say nothing about a disk other than the inner
disk `|ζ| ≤ 1/8`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same
  distance_radius_mono)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalTranslation (evaluate_congr)
open FinitePolePilotDisk (innerAgreement subst_innerAgreement inner_at)
open AnchorGermTruncation (three_step)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unit_succ (p : PTm n) : Γ ⊢[PRAAx] unit (succ p) ≐ two*unit p :=
  (pw_succ two p).eqTrans (mul_comm _ _)

/-! ### Monotonicity in the precision -/

/-- **The agreement on the inner disk is monotone in the precision.** -/
theorem inner_mono (F C p p' : PTm n) (hp : Γ ⊢[PRAAx] le p' p)
    (h : Γ ⊢[PRAAx] innerAgreement F C p) : Γ ⊢[PRAAx] innerAgreement F C p' := by
  unfold innerAgreement
  ipra_enter [hu] with [hp, h] using [subst_bounded, subst_innerAgreement, subst_radiusPoint,
    subst_unit]
  exact bounded_radius_mono_den (unit_positive _) (pw_le_pw_exp Common.one_le_two hp)
    (inner_at _ _ _ (var 0) h hu)

/-! ### Symmetry and the triangle inequality -/

theorem inner_symm (F C p : PTm n) (h : Γ ⊢[PRAAx] innerAgreement F C p) :
    Γ ⊢[PRAAx] innerAgreement C F p := by
  unfold innerAgreement
  ipra_enter [hu] with [h] using [subst_bounded, subst_innerAgreement, subst_radiusPoint,
    subst_unit]
  exact distance_symmetric _ _ _ _ (unit_positive _) (inner_at _ _ _ (var 0) h hu)

theorem inner_trans_point (F G H p u : PTm n)
    (h1 : Γ ⊢[PRAAx] innerAgreement F G (succ p)) (h2 : Γ ⊢[PRAAx] innerAgreement G H (succ p))
    (hu : Γ ⊢[PRAAx] bounded u one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate F (qmul (radiusPoint one (num 8)) u))
      (evaluate H (qmul (radiusPoint one (num 8)) u)) one (unit p) :=
  let hk := unit_positive (Γ := Γ) (succ p)
  distance_radius_mono _ _ (one+one) (unit (succ p)) one (unit p) hk (unit_positive p)
    (le_congr (by ipra_ring : Γ ⊢[PRAAx] two*unit p ≐ (one+one)*unit p)
      ((one_mul _).eqTrans (unit_succ p)).eqSymm (le_refl (two*unit p)))
    (distance_triangle_same _ _ _ one one (unit (succ p)) hk (inner_at _ _ _ u h1 hu)
      (inner_at _ _ _ u h2 hu))

/-- **The triangle inequality**: two agreements `2^-(p+1)` give the agreement `2^-p`. -/
theorem inner_trans (F G H p : PTm n)
    (h1 : Γ ⊢[PRAAx] innerAgreement F G (succ p)) (h2 : Γ ⊢[PRAAx] innerAgreement G H (succ p)) :
    Γ ⊢[PRAAx] innerAgreement F H p := by
  unfold innerAgreement
  ipra_enter [hu] with [h1, h2] using [subst_bounded, subst_innerAgreement, subst_radiusPoint,
    subst_unit]
  exact inner_trans_point _ _ _ _ (var 0) h1 h2 hu

/-- **A change of both charts**: `F'` within `2^-(p+2)` of `F`, `F` within `2^-(p+1)` of `C`, `C`
within `2^-(p+2)` of `C'`, on the inner disk, give `F'` within `2^-p` of `C'`. -/
theorem inner_bridge (F' F C C' p : PTm n)
    (hF : Γ ⊢[PRAAx] innerAgreement F' F (succ (succ p)))
    (h : Γ ⊢[PRAAx] innerAgreement F C (succ p))
    (hC : Γ ⊢[PRAAx] innerAgreement C C' (succ (succ p))) :
    Γ ⊢[PRAAx] innerAgreement F' C' p := by
  unfold innerAgreement
  ipra_enter [hu] with [hF, h, hC] using [subst_bounded, subst_innerAgreement, subst_radiusPoint,
    subst_unit]
  exact three_step _ _ _ _ _ (inner_at _ _ _ (var 0) hF hu) (inner_at _ _ _ (var 0) h hu)
    (inner_at _ _ _ (var 0) hC hu)

/-! ### Congruence -/

/-- The three arguments may be replaced by equal terms. -/
theorem inner_congr (F C p F' C' p' : PTm n) (hF : Γ ⊢[PRAAx] F ≐ F') (hC : Γ ⊢[PRAAx] C ≐ C')
    (hp : Γ ⊢[PRAAx] p ≐ p') (h : Γ ⊢[PRAAx] innerAgreement F C p) :
    Γ ⊢[PRAAx] innerAgreement F' C' p' := by
  unfold innerAgreement
  ipra_enter [hu] with [hF, hC, hp, h] using [subst_bounded, subst_innerAgreement,
    subst_radiusPoint, subst_unit]
  exact distance_congr (evaluate_congr hF (.eqRefl _)) (evaluate_congr hC (.eqRefl _)) (.eqRefl _)
    (congrAp2 powF hp (.eqRefl two)) (inner_at _ _ _ (var 0) h hu)

/-! ### Charts with the same values -/

/-- `New(ζ) ≐ Old(ζ)` at every `ζ`. -/
def valuesEqual (New Old : PTm n) : Fm PTm n := .all
  (evaluate (Syn.shift New) (var 0) ≐ evaluate (Syn.shift Old) (var 0))
ipra_subst valuesEqual [Syn.shift_subst, Syn.subst_shift]

theorem values_at (New Old ζ : PTm n) (h : Γ ⊢[PRAAx] valuesEqual New Old) :
    Γ ⊢[PRAAx] evaluate New ζ ≐ evaluate Old ζ := by
  ipra_elim h at ζ using [valuesEqual]

/-- Equal coefficient lists have the same values. -/
theorem values_of_eq (New Old : PTm n) (h : Γ ⊢[PRAAx] New ≐ Old) :
    Γ ⊢[PRAAx] valuesEqual New Old := by
  unfold valuesEqual
  ipra_enter with [h]
  exact evaluate_congr h (.eqRefl _)

/-- **An agreement with both charts replaced by charts with the same values.** -/
theorem inner_values (F C p F' C' : PTm n) (hF : Γ ⊢[PRAAx] valuesEqual F' F)
    (hC : Γ ⊢[PRAAx] valuesEqual C' C) (h : Γ ⊢[PRAAx] innerAgreement F C p) :
    Γ ⊢[PRAAx] innerAgreement F' C' p := by
  unfold innerAgreement
  ipra_enter [hu] with [hF, hC, h] using [subst_bounded, subst_valuesEqual, subst_innerAgreement,
    subst_radiusPoint, subst_unit]
  exact distance_congr (values_at _ _ _ hF).eqSymm (values_at _ _ _ hC).eqSymm (.eqRefl _) (.eqRefl _)
    (inner_at _ _ _ (var 0) h hu)

#print axioms inner_mono
#print axioms inner_symm
#print axioms inner_trans
#print axioms inner_bridge
#print axioms inner_congr
#print axioms inner_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.FootJoinAgreement
