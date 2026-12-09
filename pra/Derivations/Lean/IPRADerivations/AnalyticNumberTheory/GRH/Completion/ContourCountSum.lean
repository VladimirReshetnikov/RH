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

private def law (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len k : PTm n) : Fm PTm n :=
  le k len ⟶
    distanceBounded (rectangle (listF f) (listF g) x y (pairT k P) w h)
      (natScale (ap2 (sumF body) k cd) turn) (E*k) T

ipra_subst law

private theorem law_zero (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len : PTm n)
    (hT : Γ ⊢[PRAAx] le one T) : Γ ⊢[PRAAx] law f g body x y P w h cd turn E T len zero := by
  refine .impI ?_
  have target : Γ ⊢[PRAAx] natScale (ap2 (sumF body) zero cd) turn ≐ qzero :=
    (natScale_congr (LeanProofs.IPRA.sum_zero body cd) (.eqRefl turn)).eqTrans (natScale_zero turn)
  have base : Γ ⊢[PRAAx] distanceBounded (qzero : PTm n) qzero (E*zero) T :=
    GaussianRationalReciprocal.bound_congr (GaussianCoefficientNormOrder.qsub_self (qzero : PTm n)).eqSymm
      (.eqRefl _) (.eqRefl _) (GaussianMonicResidualRadius.zero_bounded (E*zero) T hT)
  exact (distance_congr (rectangle_list_zero f g x y P w h).eqSymm target.eqSymm (.eqRefl _) (.eqRefl _)
    base).wk

private theorem law_succ (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len k : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (fold : Γ ⊢[PRAAx] lt k len ⟶
      distanceBounded (rectangle f g x y (poleData P k) w h) (natScale (inst2 body k cd) turn) E T)
    (ih : Γ ⊢[PRAAx] law f g body x y P w h cd turn E T len k) :
    Γ ⊢[PRAAx] law f g body x y P w h cd turn E T len (succ k) := by
  refine .impI ?_
  let Δ := le (succ k) len :: Γ
  have live : Δ ⊢[PRAAx] lt k len := Prf.hyp0
  have before : Δ ⊢[PRAAx] distanceBounded (rectangle (listF f) (listF g) x y (pairT k P) w h)
      (natScale (ap2 (sumF body) k cd) turn) (E*k) T := .impE ih.wk (le_of_lt live)
  have pole := Prf.impE fold.wk live
  have target : Δ ⊢[PRAAx] qadd (natScale (ap2 (sumF body) k cd) turn) (natScale (inst2 body k cd) turn) ≐
      natScale (ap2 (sumF body) (succ k) cd) turn :=
    ((natScale_congr (LeanProofs.IPRA.sum_succ body k cd) (.eqRefl turn)).eqTrans
      (natScale_add (ap2 (sumF body) k cd) (inst2 body k cd) turn)).eqSymm
  exact distance_congr (rectangle_list_succ f g x y k P w h).eqSymm target (by ipra_ring) (.eqRefl _)
    (sum_distance _ _ _ _ _ _ _ hT.wk before pole)

/-- The rectangle sum of the row of `len` poles is within `(E · len)/T` of the sum of the weights
`body(i)` of the poles times `turn`, if every pole is within `E/T` of its weight times `turn`. -/
theorem rectangle_list_count (f g : PR 3) (body : PTm 2) (x y P w h cd turn E T len : PTm n)
    (hT : Γ ⊢[PRAAx] le one T)
    (folds : Γ ⊢[PRAAx] poleFolds f g body x y P w h cd turn E T len) :
    Γ ⊢[PRAAx] distanceBounded (rectangle (listF f) (listF g) x y (pairT len P) w h)
      (natScale (ap2 (sumF body) len cd) turn) (E*len) T := by
  have all : Γ ⊢[PRAAx] .all (law f g body (Syn.shift x) (Syn.shift y) (Syn.shift P) (Syn.shift w)
      (Syn.shift h) (Syn.shift cd) (Syn.shift turn) (Syn.shift E) (Syn.shift T) (Syn.shift len) (var 0)) := by
    ipra_qfind (⟨trivial, trivial⟩) [subst_law]
    · exact law_zero f g body x y P w h cd turn E T len hT
    · exact law_succ f g body _ _ _ _ _ _ _ _ _ _ _ (Order.shift_one_le hT).wk folds.allOpen.wk Prf.hyp0
  have rule : Γ ⊢[PRAAx] law f g body x y P w h cd turn E T len len := by
    simpa only [subst_law, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE len
  exact .impE rule (le_refl len)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountSum
