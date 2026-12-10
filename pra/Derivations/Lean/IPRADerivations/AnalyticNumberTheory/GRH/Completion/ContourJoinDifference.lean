import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ContourCountRows
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The row of the difference of two sampled rows

For two sampled rows `f`, `f'` (programs with three arguments, as
`RetainedRectangleSubdivision.rectangle` takes them) the row `differenceF f f'` reads a pair of
data and samples the difference:

  `ap3 (differenceF f f') x b (pairT u u') = ap3 f x b u − ap3 f' x b u'`     (`difference_at`).

Both rows are sampled at the same node `(x, b)`, each with its own datum. Proved here, for
arbitrary terms in an arbitrary context:

* `segment_difference`: a side sum of the difference row is the difference of the two side sums;
* `signed_difference`: the signed combination of four differences is the difference of the two
  signed combinations;
* `rectangle_difference`: the rectangle sum of the difference rows is the difference of the two
  rectangle sums,

  `rectangle (differenceF f f') (differenceF g g') x y (pairT u u') w h =
     rectangle f g x y u w h − rectangle f' g' x y u' w h`.

Nothing about the values of the rectangle sums is proved here; there are no hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinDifference

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianNameArithmetic (sum_difference)
open RetainedRectangleAntiderivative (signed)
open RetainedRectangleSubdivision (segment subst_segment rectangle)
open ContourCountRows (segment_zero segment_succ)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The sample of the difference row at the node `(x, b)` with the datum `u = pairT u₁ u₂`. -/
def differenceValue (f f' : PR 3) (x b u : PTm n) : PTm n :=
  qsub (ap3 f x b (fstT u)) (ap3 f' x b (sndT u))

ipra_subst differenceValue

/-- The row of the difference of the rows `f` and `f'`. -/
def differenceF (f f' : PR 3) : PR 3 := PTm.toPR (differenceValue f f' (var 0) (var 1) (var 2))

/-- The sample of the difference row is the difference of the samples. -/
theorem difference_at (f f' : PR 3) (x b u u' : PTm n) :
    Γ ⊢[PRAAx] ap3 (differenceF f f') x b (pairT u u') ≐ qsub (ap3 f x b u) (ap3 f' x b u') := by
  have run : Γ ⊢[PRAAx] ap3 (differenceF f f') x b (pairT u u') ≐
      differenceValue f f' x b (pairT u u') := by
    simpa only [differenceF, ap3, subst_differenceValue, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (differenceValue f f' (var 0) (var 1) (var 2) : PTm 3) ![x, b, pairT u u']
  exact run.eqTrans (qsub_congr (congrAp3 f (.eqRefl x) (.eqRefl b) (fst_pair u u'))
    (congrAp3 f' (.eqRefl x) (.eqRefl b) (snd_pair u u')))

/-! ## Side sums -/

private def subLaw (f f' : PR 3) (a b u u' m : PTm n) : Fm PTm n :=
  segment (differenceF f f') a b (pairT u u') m ≐ qsub (segment f a b u m) (segment f' a b u' m)

ipra_subst subLaw

private theorem sub_law_zero (f f' : PR 3) (a b u u' : PTm n) : Γ ⊢[PRAAx] subLaw f f' a b u u' zero :=
  (segment_zero _ _ _ _).eqTrans
    ((qsub_congr (segment_zero f a b u) (segment_zero f' a b u')).eqTrans
      (GaussianCoefficientNormOrder.qsub_self (qzero : PTm n))).eqSymm

private theorem sub_law_succ (f f' : PR 3) (a b u u' m : PTm n)
    (ih : Γ ⊢[PRAAx] subLaw f f' a b u u' m) : Γ ⊢[PRAAx] subLaw f f' a b u u' (succ m) :=
  (segment_succ (differenceF f f') a b (pairT u u') m).eqTrans
    ((qadd_congr ih (difference_at f f' (a+m) b u u')).eqTrans
      ((sum_difference _ _ _ _).eqSymm.eqTrans
        (qsub_congr (segment_succ f a b u m).eqSymm (segment_succ f' a b u' m).eqSymm)))

/-- A side sum of the difference row is the difference of the two side sums. -/
theorem segment_difference (f f' : PR 3) (a b u u' m : PTm n) :
    Γ ⊢[PRAAx] segment (differenceF f f') a b (pairT u u') m ≐
      qsub (segment f a b u m) (segment f' a b u' m) := by
  have all : Γ ⊢[PRAAx] .all (subLaw f f' (Syn.shift a) (Syn.shift b) (Syn.shift u) (Syn.shift u')
      (var 0)) := by
    ipra_qfind [subst_subLaw]
    · exact sub_law_zero f f' a b u u'
    · exact sub_law_succ f f' _ _ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] subLaw f f' a b u u' m
  simpa only [subst_subLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

/-! ## Rectangle sums -/

/-- The signed combination of four differences. -/
theorem signed_difference (a b c d A B C D : PTm n) :
    Γ ⊢[PRAAx] signed (qsub a A) (qsub b B) (qsub c C) (qsub d D) ≐
      qsub (signed a b c d) (signed A B C D) := by
  unfold signed
  ipra_gauss_eq

/-- The rectangle sum of the difference rows is the difference of the two rectangle sums. -/
theorem rectangle_difference (f g f' g' : PR 3) (x y u u' w h : PTm n) :
    Γ ⊢[PRAAx] rectangle (differenceF f f') (differenceF g g') x y (pairT u u') w h ≐
      qsub (rectangle f g x y u w h) (rectangle f' g' x y u' w h) :=
  (qsub_congr (qadd_congr (qsub_congr (segment_difference f f' x y u u' w)
    (segment_difference f f' x (y+h) u u' w)) (segment_difference g g' y (x+w) u u' h))
    (segment_difference g g' y x u u' h)).eqTrans (signed_difference _ _ _ _ _ _ _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourJoinDifference
