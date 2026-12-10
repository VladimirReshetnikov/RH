import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRows

/-!
# Rows with equal samples at the nodes have equal rectangle sums

`RetainedRectangleSubdivision.segment f a b u m` adds the samples `ap3 f (a+i) b u` for `i < m`, and
`rectangle f g x y u w h` is the signed combination of four such side sums. Two rows `f` (datum
`u`, first index `a`, fixed coordinate `b`) and `f'` (datum `u'`, first index `a'`, fixed coordinate
`b'`) have equal samples on a side of `m` cells when, for every `i < m`,

  `ap3 f (a+i) b u = ap3 f' (a'+i) b' u'`

(`samplesEqual`, one object-level universally quantified formula per side). The two rows may be
different programs, with different data and different index origins.

* `samples_equal_at`: the formula at a term index.
* `segment_samples_congr`: the two side sums are then equal
  (`GaussianRationalFiniteSum.sum_congr_bounded`).
* `rectangle_samples_congr`: if the four sides of the rectangle with corner `(x, y)` of the rows
  `(f, g)` and the four sides of the rectangle with corner `(x', y')` of the rows `(f', g')`, both
  `w` cells wide and `h` cells high, have equal samples, the two rectangle sums are equal.
* `rectangle_samples_congr_same`: the same with a common corner.

The only hypotheses are the four formulas `samplesEqual`; the module proves no equality of the
samples of concrete rows.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinSamples

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open RetainedRectangleSubdivision (segment segmentBody segmentData subst_segmentData segment_at rectangle)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rows `f` (datum `u`, first index `a`, fixed coordinate `b`) and `f'` (datum `u'`, first
index `a'`, fixed coordinate `b'`) have equal samples at the `m` nodes of a side. -/
def samplesEqual (f f' : PR 3) (a b u a' b' u' m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    ap3 f (Syn.shift a+var 0) (Syn.shift b) (Syn.shift u) ≐
      ap3 f' (Syn.shift a'+var 0) (Syn.shift b') (Syn.shift u'))

/-- The equality of the samples at one node, for a term index. -/
theorem samples_equal_at (f f' : PR 3) (a b u a' b' u' m j : PTm n)
    (h : Γ ⊢[PRAAx] samplesEqual f f' a b u a' b' u' m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] ap3 f (a+j) b u ≐ ap3 f' (a'+j) b' u' := by
  have rule : Γ ⊢[PRAAx] lt j m ⟶ ap3 f (a+j) b u ≐ ap3 f' (a'+j) b' u' := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_ap3, PTm.subst_add, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift] using h.allE j
  exact .impE rule hj

/-- Side sums of rows with equal samples at the nodes are equal. -/
theorem segment_samples_congr (f f' : PR 3) (a b u a' b' u' m : PTm n)
    (h : Γ ⊢[PRAAx] samplesEqual f f' a b u a' b' u' m) :
    Γ ⊢[PRAAx] segment f a b u m ≐ segment f' a' b' u' m := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (segmentBody f) (segmentBody f') m
    (segmentData a b u) (segmentData a' b' u') (.allI (.impI ?_))
  let s (z : PTm n) := Syn.shift z
  let j : PTm (n+1) := var 0
  let Δ := lt j (s m) :: Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] ap3 f (s a+j) (s b) (s u) ≐ ap3 f' (s a'+j) (s b') (s u') :=
    .impE h.allOpen.wk Prf.hyp0
  simpa only [s, j, Δ, Syn.shift, subst_segmentData] using
    (segment_at (Γ := Δ) f (s a) (s b) (s u) j).eqTrans
      (h'.eqTrans (segment_at (Γ := Δ) f' (s a') (s b') (s u') j).eqSymm)

/-- Rectangle sums of rows with equal samples at the nodes of the four sides are equal. The two
rectangles may have different corners and the rows different data. -/
theorem rectangle_samples_congr (f g f' g' : PR 3) (x y u x' y' u' w h : PTm n)
    (bottom : Γ ⊢[PRAAx] samplesEqual f f' x y u x' y' u' w)
    (top : Γ ⊢[PRAAx] samplesEqual f f' x (y+h) u x' (y'+h) u' w)
    (right : Γ ⊢[PRAAx] samplesEqual g g' y (x+w) u y' (x'+w) u' h)
    (left : Γ ⊢[PRAAx] samplesEqual g g' y x u y' x' u' h) :
    Γ ⊢[PRAAx] rectangle f g x y u w h ≐ rectangle f' g' x' y' u' w h :=
  qsub_congr (qadd_congr (qsub_congr (segment_samples_congr f f' x y u x' y' u' w bottom)
    (segment_samples_congr f f' x (y+h) u x' (y'+h) u' w top))
    (segment_samples_congr g g' y (x+w) u y' (x'+w) u' h right))
    (segment_samples_congr g g' y x u y' x' u' h left)

/-- The same on one rectangle: two rows with equal samples at the nodes of the contour have equal
rectangle sums. -/
theorem rectangle_samples_congr_same (f g f' g' : PR 3) (x y u u' w h : PTm n)
    (bottom : Γ ⊢[PRAAx] samplesEqual f f' x y u x y u' w)
    (top : Γ ⊢[PRAAx] samplesEqual f f' x (y+h) u x (y+h) u' w)
    (right : Γ ⊢[PRAAx] samplesEqual g g' y (x+w) u y (x+w) u' h)
    (left : Γ ⊢[PRAAx] samplesEqual g g' y x u y x u' h) :
    Γ ⊢[PRAAx] rectangle f g x y u w h ≐ rectangle f' g' x y u' w h :=
  rectangle_samples_congr f g f' g' x y u x y u' w h bottom top right left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinSamples
