import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Closure.RetainedPerronExteriorWinding

/-!
# The row of a finite list of simple poles on a rectangle mesh

`RetainedRectangleSubdivision.rectangle f g x y u w h` is the rectangle sum of two sampled rows
`f` (horizontal sides) and `g` (vertical sides) with datum `u`. The weighted pole rows
`RetainedInteriorWeightedPole.horizontalF`, `verticalF` sample `step · c/(z − r)` and read the mesh,
the pole `r` and the residue `c` from the datum `data J S U r c`.

This module builds, for an arbitrary row `f`, the row `listF f` whose sample at a node is the sum
over the first `k` entries of a list `R` of the samples of `f` at the same node with the datum
of the `i`-th pole of residue `1`:

  `ap3 (listF f) x b (pairT k P) = Σ_{i<k} ap3 f x b (poleData P i)`,
  `poleData (meshData J S U R) i = data J S U (entry R i) qone`.

So `listF horizontalF`, `listF verticalF` with the datum `pairT k (meshData J S U R)` are the rows
of `Σ_{i<k} 1/(z − R_i)` (with the mesh weights of the two pole rows). The count `k` is a term of
the datum, so that the rows can be used in an induction over the list. Proved here, for arbitrary
terms in an arbitrary context:

* `list_at`, `list_zero`, `list_succ`: the sample of `listF f` as a finite sum, and its recurrence;
* `segment_list_zero`, `segment_list_succ`: a side sum of `listF f` over `k + 1` poles is the side
  sum over `k` poles plus the side sum of `f` at the `k`-th pole;
* `rectangle_list_zero`, `rectangle_list_succ`: the same for the rectangle sum. This is the
  exchange of the sum over the nodes with the sum over the poles, one pole at a time.

Nothing about the values of the rectangle sums is proved here; there are no hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (qone subst_qone)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr qzero_add qzero_canonical)
open GaussianRationalFiniteSum (add_shuffle)
open GaussianNameArithmetic (sum_difference)
open RetainedRectangleAntiderivative (signed)
open RetainedRectangleSubdivision (segment segmentBody segmentData segment_at subst_segment rectangle)
open RetainedInteriorWeightedPole (data)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The mesh parameters of the pole rows and the list of poles. -/
def meshData (J S U R : PTm n) : PTm n := pairT (pairT (pairT J S) U) R

/-- The datum of the weighted pole row at the `i`-th pole of the list, with residue `1`. -/
def poleData (P i : PTm n) : PTm n :=
  pairT (fstT (fstT P)) (pairT (sndT (fstT P)) (pairT (entry (sndT P) i) qone))

ipra_subst meshData
ipra_subst poleData [subst_entry, subst_qone]

theorem pole_data_congr {P P' i i' : PTm n} (hP : Γ ⊢[PRAAx] P ≐ P') (hi : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] poleData P i ≐ poleData P' i' :=
  Common.congrPairT (congrFst (congrFst hP))
    (Common.congrPairT (congrSnd (congrFst hP))
      (Common.congrPairT (entry_congr (congrSnd hP) hi) (.eqRefl _)))

/-- The datum of the `i`-th pole is the datum of the weighted pole rows at that pole. -/
theorem pole_data_at (J S U R i : PTm n) :
    Γ ⊢[PRAAx] poleData (meshData J S U R) i ≐ data J S U (entry R i) qone := by
  have a := fst_pair (Γ := Γ) (pairT (pairT J S) U) R
  have b := snd_pair (Γ := Γ) (pairT (pairT J S) U) R
  exact Common.congrPairT a.fstE
    (Common.congrPairT a.sndE (Common.congrPairT (entry_congr b (.eqRefl i)) (.eqRefl _)))

/-- The summand of the list row: the sample of `f` at the node stored in the datum, at the pole
with index `var 0`. -/
def listBody (f : PR 3) : PTm 2 :=
  ap3 f (fstT (fstT (var 1))) (sndT (fstT (var 1))) (poleData (sndT (var 1)) (var 0))

/-- The sample of the list row at the node `(x, b)` with the datum `u = pairT k P`. -/
def listValue (f : PR 3) (x b u : PTm n) : PTm n :=
  GaussianRationalFiniteSum.sum (listBody f) (fstT u) (pairT (pairT x b) (sndT u))

ipra_subst listValue [GaussianRationalFiniteSum.subst_sum]

/-- The row of the sum over a list of poles of the row `f`. -/
def listF (f : PR 3) : PR 3 := PTm.toPR (listValue f (var 0) (var 1) (var 2))

theorem list_body_at (f : PR 3) (x b P i : PTm n) :
    Γ ⊢[PRAAx] inst2 (listBody f) i (pairT (pairT x b) P) ≐ ap3 f x b (poleData P i) := by
  simp only [listBody, inst2, subst_ap3, subst_poleData, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT x b) P
  have c := snd_pair (Γ := Γ) (pairT x b) P
  exact congrAp3 f a.fstE a.sndE (pole_data_congr c (.eqRefl i))

/-- The sample of the list row is the finite sum of the samples at the poles. -/
theorem list_at (f : PR 3) (x b k P : PTm n) :
    Γ ⊢[PRAAx] ap3 (listF f) x b (pairT k P) ≐
      GaussianRationalFiniteSum.sum (listBody f) k (pairT (pairT x b) P) := by
  have run : Γ ⊢[PRAAx] ap3 (listF f) x b (pairT k P) ≐ listValue f x b (pairT k P) := by
    simpa only [listF, ap3, subst_listValue, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] using
      toPR_eq (Γ := Γ) (listValue f (var 0) (var 1) (var 2) : PTm 3) ![x, b, pairT k P]
  exact run.eqTrans (GaussianRationalFiniteSum.sum_index_congr _ (fst_pair k P)
    (Common.congrPairT (.eqRefl _) (snd_pair k P)))

theorem list_zero (f : PR 3) (x b P : PTm n) :
    Γ ⊢[PRAAx] ap3 (listF f) x b (pairT zero P) ≐ qzero :=
  (list_at f x b zero P).eqTrans (GaussianRationalFiniteSum.sum_zero _ _)

/-- One more pole adds its sample at every node. -/
theorem list_succ (f : PR 3) (x b k P : PTm n) :
    Γ ⊢[PRAAx] ap3 (listF f) x b (pairT (succ k) P) ≐
      qadd (ap3 (listF f) x b (pairT k P)) (ap3 f x b (poleData P k)) :=
  (list_at f x b (succ k) P).eqTrans
    ((GaussianRationalFiniteSum.sum_succ (listBody f) k (pairT (pairT x b) P)).eqTrans
      (qadd_congr (list_at f x b k P).eqSymm (list_body_at f x b P k)))

/-! ## Side sums -/

theorem segment_zero (f : PR 3) (a b u : PTm n) : Γ ⊢[PRAAx] segment f a b u zero ≐ qzero :=
  GaussianRationalFiniteSum.sum_zero (segmentBody f) (segmentData a b u)

theorem segment_succ (f : PR 3) (a b u i : PTm n) :
    Γ ⊢[PRAAx] segment f a b u (succ i) ≐ qadd (segment f a b u i) (ap3 f (a+i) b u) :=
  (GaussianRationalFiniteSum.sum_succ (segmentBody f) i (segmentData a b u)).eqTrans
    (qadd_congr (.eqRefl _) (segment_at f a b u i))

private def emptyLaw (f : PR 3) (a b P m : PTm n) : Fm PTm n :=
  segment (listF f) a b (pairT zero P) m ≐ qzero

ipra_subst emptyLaw

/-- The side sum of the row of the empty list is zero. -/
theorem segment_list_zero (f : PR 3) (a b P m : PTm n) :
    Γ ⊢[PRAAx] segment (listF f) a b (pairT zero P) m ≐ qzero := by
  have all : Γ ⊢[PRAAx] .all (emptyLaw f (Syn.shift a) (Syn.shift b) (Syn.shift P) (var 0)) := by
    ipra_qfind [subst_emptyLaw]
    · exact segment_zero _ _ _ _
    · exact (segment_succ _ _ _ _ _).eqTrans
        ((qadd_congr Prf.hyp0 (list_zero f _ _ _)).eqTrans (qzero_add qzero qzero_canonical))
  change Γ ⊢[PRAAx] emptyLaw f a b P m
  simpa only [subst_emptyLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

private def addLaw (f : PR 3) (a b k P m : PTm n) : Fm PTm n :=
  segment (listF f) a b (pairT (succ k) P) m ≐
    qadd (segment (listF f) a b (pairT k P) m) (segment f a b (poleData P k) m)

ipra_subst addLaw

private theorem add_law_zero (f : PR 3) (a b k P : PTm n) : Γ ⊢[PRAAx] addLaw f a b k P zero :=
  (segment_zero _ _ _ _).eqTrans
    ((qadd_congr (segment_zero _ _ _ _) (segment_zero _ _ _ _)).eqTrans
      (qzero_add qzero qzero_canonical)).eqSymm

private theorem add_law_succ (f : PR 3) (a b k P m : PTm n) (ih : Γ ⊢[PRAAx] addLaw f a b k P m) :
    Γ ⊢[PRAAx] addLaw f a b k P (succ m) :=
  (segment_succ (listF f) a b (pairT (succ k) P) m).eqTrans
    ((qadd_congr ih (list_succ f (a+m) b k P)).eqTrans
      ((add_shuffle _ _ _ _).eqTrans
        (qadd_congr (segment_succ (listF f) a b (pairT k P) m).eqSymm
          (segment_succ f a b (poleData P k) m).eqSymm)))

/-- The side sum over `k + 1` poles is the side sum over `k` poles plus that of the `k`-th pole. -/
theorem segment_list_succ (f : PR 3) (a b k P m : PTm n) :
    Γ ⊢[PRAAx] segment (listF f) a b (pairT (succ k) P) m ≐
      qadd (segment (listF f) a b (pairT k P) m) (segment f a b (poleData P k) m) := by
  have all : Γ ⊢[PRAAx] .all (addLaw f (Syn.shift a) (Syn.shift b) (Syn.shift k) (Syn.shift P) (var 0)) := by
    ipra_qfind [subst_addLaw]
    · exact add_law_zero f a b k P
    · exact add_law_succ f _ _ _ _ _ Prf.hyp0
  change Γ ⊢[PRAAx] addLaw f a b k P m
  simpa only [subst_addLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE m

/-! ## Rectangle sums -/

/-- The signed combination of the four sides is additive. -/
theorem signed_add (a b c d A B C D : PTm n) :
    Γ ⊢[PRAAx] qadd (signed a b c d) (signed A B C D) ≐
      signed (qadd a A) (qadd b B) (qadd c C) (qadd d D) := by
  let x := qadd (qsub a b) c
  let y := qadd (qsub A B) C
  have e := qsub_congr ((add_shuffle (Γ := Γ) (qsub a b) c (qsub A B) C).eqTrans
    (qadd_congr (sum_difference a b A B).eqSymm (.eqRefl _))) (.eqRefl (qadd d D))
  exact (sum_difference x d y D).eqSymm.eqTrans e

theorem signed_zero : Γ ⊢[PRAAx] signed (qzero : PTm n) qzero qzero qzero ≐ qzero := by
  have z := GaussianCoefficientNormOrder.qsub_self (Γ := Γ) (qzero : PTm n)
  exact (qsub_congr ((qadd_congr z (.eqRefl qzero)).eqTrans (qzero_add qzero qzero_canonical))
    (.eqRefl qzero)).eqTrans z

/-- The rectangle sum of the row of the empty list is zero. -/
theorem rectangle_list_zero (f g : PR 3) (x y P w h : PTm n) :
    Γ ⊢[PRAAx] rectangle (listF f) (listF g) x y (pairT zero P) w h ≐ qzero :=
  (qsub_congr (qadd_congr (qsub_congr (segment_list_zero f x y P w) (segment_list_zero f x (y+h) P w))
    (segment_list_zero g y (x+w) P h)) (segment_list_zero g y x P h)).eqTrans signed_zero

/-- The rectangle sum over `k + 1` poles is the rectangle sum over `k` poles plus the rectangle sum
of the `k`-th pole, on the same mesh. -/
theorem rectangle_list_succ (f g : PR 3) (x y k P w h : PTm n) :
    Γ ⊢[PRAAx] rectangle (listF f) (listF g) x y (pairT (succ k) P) w h ≐
      qadd (rectangle (listF f) (listF g) x y (pairT k P) w h) (rectangle f g x y (poleData P k) w h) :=
  (qsub_congr (qadd_congr (qsub_congr (segment_list_succ f x y k P w) (segment_list_succ f x (y+h) k P w))
    (segment_list_succ g y (x+w) k P h)) (segment_list_succ g y x k P h)).eqTrans
      (signed_add _ _ _ _ _ _ _ _).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ContourCountRows
