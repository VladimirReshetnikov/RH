import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRows

/-!
# Adding the rectangle sums of the poles of a list

Let `f`, `g` be two sampled rows, `listF f`, `listF g` the rows of the sum over a list of poles
(`ContourCountRows`), `body` a natural-number summand and `turn` a Gaussian rational. Suppose that
for every index `i < len` the rectangle sum of the `i`-th pole is within `E/T` of
`body(i) · turn` (`poleFolds`, one object-level universally quantified hypothesis). Then the
rectangle sum of the row of the first `len` poles is within `(E · len)/T` of
`(Σ_{i<len} body(i)) · turn`:

* `rectangle_list_count`.

The proof is a quantifier-free induction on the number of poles, with
`ContourCountRows.rectangle_list_succ` and the triangle inequality at the common denominator `T`.
The product of a natural number with a Gaussian rational is
`GaussianRationalNaturalScale.natScale`.

The only hypotheses are `1 ≤ T` and `poleFolds`; this module does not prove any estimate of the
rectangle sum of a single pole.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNameArithmetic (sum_distance)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_add natScale_zero natScale_congr)
open RetainedRectangleSubdivision (rectangle subst_rectangle)
open ContourCountRows (listF poleData subst_poleData rectangle_list_zero rectangle_list_succ)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every pole with index below `len` has its rectangle sum within `E/T` of `body(i) · turn`. -/
def poleFolds (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift len) ⟶
    distanceBounded
      (rectangle f g (Syn.shift x) (Syn.shift y) (poleData (Syn.shift P) (var 0)) (Syn.shift w) (Syn.shift h))
      (natScale (inst2 body (var 0) (Syn.shift cd)) (Syn.shift turn)) (Syn.shift E) (Syn.shift T))

private def law (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T k : PTm n) : Fm PTm n :=
  distanceBounded (rectangle (listF f) (listF g) x y (pairT k P) w h)
    (natScale (ap2 (sumF body) k cd) turn) (E*k) T

ipra_subst law

/-- The rectangle sum of the row of `len` poles is within `(E · len)/T` of the sum of the weights
`body(i)` of the poles times `turn`, if every pole is within `E/T` of its weight times `turn`. -/
theorem rectangle_list_count (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (folds : Γ ⊢[PRAAx] poleFolds f g body x y P w h cd turn E T len) :
    Γ ⊢[PRAAx] distanceBounded (rectangle (listF f) (listF g) x y (pairT len P) w h)
      (natScale (ap2 (sumF body) len cd) turn) (E*len) T := by
  ipra_qfind_upto len with (law f g body (Syn.shift x) (Syn.shift y) (Syn.shift P) (Syn.shift w)
      (Syn.shift h) (Syn.shift cd) (Syn.shift turn) (Syn.shift E) (Syn.shift T) (var 0))
    (trivial) [law, subst_law]
  · exact distance_congr (rectangle_list_zero f g x y P w h).eqSymm
      ((natScale_congr (LeanProofs.IPRA.sum_zero body cd) (.eqRefl turn)).eqTrans
        (natScale_zero turn)).eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bound_congr
        (GaussianCoefficientNormOrder.qsub_self (qzero : PTm n)).eqSymm (.eqRefl _) (.eqRefl _)
        (GaussianMonicResidualRadius.zero_bounded (E*zero) T hT))
  · exact distance_congr (rectangle_list_succ f g _ _ _ _ _ _).eqSymm
      ((natScale_congr (LeanProofs.IPRA.sum_succ body _ _) (.eqRefl _)).eqTrans
        (natScale_add _ _ _)).eqSymm (by ipra_ring) (.eqRefl _)
      (sum_distance _ _ _ _ _ _ _ (Order.shift_one_le hT).wk2 Prf.hyp1
        (Prf.impE folds.allOpen.wk2 Prf.hyp0))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountSum
