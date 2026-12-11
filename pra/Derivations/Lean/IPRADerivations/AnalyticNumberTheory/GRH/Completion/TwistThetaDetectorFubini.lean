import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMarkedFirstMoment
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiniteFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Transpose the finite detector quadrature with the same original mark
on every time observation of a candidate. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorFubini

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalLinearProduct (rational_eq_of_code)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalArithmetic (multiply subst_multiply)
open RationalConvexSecants (scale)
open RationalFiniteFubini (row column rowFirst columnFirst)
open RationalSumLinearity (scaledSum scaled_term sum_homogeneous)
open TwistChoiceSelection (markedBody)
open TwistThetaMarkedFirstMoment (firstMoment first_moment_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def mark (detector : PTm 2) (i y : PTm n) : PTm n :=
  inst2 (markedBody detector) (succ i) y

ipra_subst mark [subst_inst2]

/-- One unmasked quadrature entry includes its panel weight. -/
def weightedEntries (f : PTm 3) (weight : PTm 2) : PTm 3 :=
  multiply (inst2 weight (var 1) (var 2)) (inst3 f (var 0) (var 1) (var 2))

/-- The parameter packs the fixed selector input and the panel data.
The mark depends only on the candidate and the selector input. -/
def markedEntries (detector : PTm 2) (f : PTm 3) : PTm 3 :=
  scale (mark detector (var 0) (fstT (var 2))) (inst3 f (var 0) (var 1) (sndT (var 2)))

@[simp] theorem weighted_entry_at (f : PTm 3) (weight : PTm 2) (i t x : PTm n) :
    inst3 (weightedEntries f weight) i t x = multiply (inst2 weight t x) (inst3 f i t x) := by
  change Syn.subst ![i, t, x] (weightedEntries f weight) = _
  simp only [weightedEntries, subst_multiply, subst_inst2, subst_inst3,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

theorem marked_entry_at (detector : PTm 2) (f : PTm 3) (i t y x : PTm n) :
    Γ ⊢[PRAAx] inst3 (markedEntries detector f) i t (pairT y x) ≐
      scale (inst2 (markedBody detector) (succ i) y) (inst3 f i t x) := by
  have read := congrInst2 (Γ := Γ) (markedBody detector) (.eqRefl (succ i)) (fst_pair y x)
  have first := by ipra_congr (natCode (var 0) : PTm 1) with [read] using [subst_natCode]
  have second := congrInst3 (Γ := Γ) f (.eqRefl i) (.eqRefl t) (snd_pair y x)
  change Γ ⊢[PRAAx] Syn.subst ![i, t, pairT y x] (markedEntries detector f) ≐ _
  simp only [markedEntries, scale, subst_multiply, subst_natCode, subst_mark,
    subst_fstT, subst_sndT, subst_inst3, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simpa only [mark] using multiply_congr first second

/-- The mark is fixed across all columns of a candidate's row. -/
theorem marked_row_at (detector : PTm 2) (g : PTm 3) (i P y x : PTm n) :
    Γ ⊢[PRAAx] row (markedEntries detector g) i P (pairT y x) ≐
      scale (inst2 (markedBody detector) (succ i) y) (row g i P x) := by
  let c := natCode (mark detector i y)
  refine Prf.eqTrans (t := scaledSum (GaussianRationalFubini.rowBody g) P c (pairT i x)) ?_
    (sum_homogeneous (GaussianRationalFubini.rowBody g) P c (pairT i x))
  unfold row scaledSum
  ipra_qsum_congr [hi] using [subst_pairT, c, subst_mark, subst_natCode]
  let Δ := lt (var 0) (Syn.shift P) :: Γ.map Fm.shift
  have left := (GaussianRationalFubini.row_entry (Γ := Δ) (markedEntries detector g)
    (Syn.shift i) (var 0) (pairT (Syn.shift y) (Syn.shift x))).eqTrans
      (marked_entry_at detector g (Syn.shift i) (var 0) (Syn.shift y) (Syn.shift x))
  have right := (scaled_term (Γ := Δ) (GaussianRationalFubini.rowBody g) (var 0)
    (natCode (mark detector (Syn.shift i) (Syn.shift y))) (pairT (Syn.shift i) (Syn.shift x))).eqTrans
      (multiply_congr (.eqRefl _) (GaussianRationalFubini.row_entry g (Syn.shift i) (var 0) (Syn.shift x)))
  simpa only [RationalFiniteSum.term, GaussianRationalFubini.row_body_at, Syn.shift, Δ, c, subst_natCode, subst_mark]
    using rational_eq_of_code (left.eqTrans right.eqSymm)

/-- The candidate's score is the full time fold, charged once by the
original mark for that positive candidate slot. -/
theorem marked_score_at (detector weight : PTm 2) (f : PTm 3) (i P y x : PTm n) :
    Γ ⊢[PRAAx] row (markedEntries detector (weightedEntries f weight)) i P (pairT y x) ≐
      scale (inst2 (markedBody detector) (succ i) y) (row (weightedEntries f weight) i P x) :=
  marked_row_at detector (weightedEntries f weight) i P y x

theorem column_first_moment (detector : PTm 2) (f : PTm 3) (t X y x : PTm n) :
    Γ ⊢[PRAAx] column (markedEntries detector f) t X (pairT y x) ≐
      firstMoment detector (GaussianRationalFubini.columnBody f) X y (pairT t x) := by
  apply first_moment_congr
  ipra_enter [_hi] using [subst_pairT]
  let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
  have left := (GaussianRationalFubini.column_entry (Γ := Δ) (markedEntries detector f)
    (var 0) (Syn.shift t) (pairT (Syn.shift y) (Syn.shift x))).eqTrans
      (marked_entry_at detector f (var 0) (Syn.shift t) (Syn.shift y) (Syn.shift x))
  have right := multiply_congr (.eqRefl (natCode (mark detector (var 0) (Syn.shift y))))
    (GaussianRationalFubini.column_entry (Γ := Δ) f (var 0) (Syn.shift t) (Syn.shift x))
  simpa only [GaussianRationalFubini.column_body_at, mark, scale, Δ, Syn.shift] using left.eqTrans right.eqSymm

/-- At a fixed panel the column is the literal marked candidate sum
multiplied by that panel's common rational weight. -/
theorem weighted_first_moment_at (detector weight : PTm 2) (f : PTm 3) (t X y x : PTm n) :
    Γ ⊢[PRAAx] column (markedEntries detector (weightedEntries f weight)) t X (pairT y x) ≐
      multiply (inst2 weight t x)
        (firstMoment detector (GaussianRationalFubini.columnBody f) X y (pairT t x)) := by
  let a := GaussianRationalFubini.columnBody (markedEntries detector f)
  let c := inst2 weight t x
  let data := pairT t (pairT y x)
  have scaleFold : Γ ⊢[PRAAx] column (markedEntries detector (weightedEntries f weight)) t X (pairT y x) ≐
      scaledSum a X c data := by
    unfold column scaledSum
    ipra_qsum_congr [hi] using [subst_inst2, subst_pairT, c, data]
    let Δ := lt (var 0) (Syn.shift X) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let s := Syn.shift t
    let u := Syn.shift x
    let v := Syn.shift y
    let k := inst2 weight s u
    let b := natCode (mark detector i v)
    let sample := inst3 f i s u
    have left := (GaussianRationalFubini.column_entry (Γ := Δ) (markedEntries detector (weightedEntries f weight))
      i s (pairT v u)).eqTrans (marked_entry_at detector (weightedEntries f weight) i s v u)
    have rightMarked := (GaussianRationalFubini.column_entry (Γ := Δ) (markedEntries detector f)
      i s (pairT v u)).eqTrans (marked_entry_at detector f i s v u)
    have right := (scaled_term (Γ := Δ) a i k (pairT s (pairT v u))).eqTrans
      (multiply_congr (.eqRefl _) rightMarked)
    have flip : Δ ⊢[PRAAx] multiply b (multiply k sample) ≐ multiply k (multiply b sample) :=
      (multiply_associative b k sample).eqSymm.eqTrans
        ((multiply_congr (multiply_commutative b k) (.eqRefl _)).eqTrans (multiply_associative k b sample))
    have exactLeft : Δ ⊢[PRAAx]
        inst2 (GaussianRationalFubini.columnBody (markedEntries detector (weightedEntries f weight))) i
          (pairT s (pairT v u)) ≐ multiply b (multiply k sample) := by
      simpa only [weighted_entry_at, scale, b, k, sample, mark] using left
    simpa only [RationalFiniteSum.term, GaussianRationalFubini.column_body_at, Δ, i, s, u, v, k, Syn.shift] using
      rational_eq_of_code (exactLeft.eqTrans (flip.eqTrans right.eqSymm))
  exact scaleFold.eqTrans ((sum_homogeneous a X c data).eqTrans
    (multiply_congr (.eqRefl _) (column_first_moment detector f t X y x)))

/-- Sum the same masked detector entries in candidate order or in
quadrature-panel order. The two sums return identical rational codes. -/
theorem interchange (detector weight : PTm 2) (f : PTm 3) (X P y x : PTm n) :
    Γ ⊢[PRAAx] rowFirst (markedEntries detector (weightedEntries f weight)) X P (pairT y x) ≐
      columnFirst (markedEntries detector (weightedEntries f weight)) X P (pairT y x) :=
  RationalFiniteFubini.fubini (markedEntries detector (weightedEntries f weight)) X P (pairT y x)

#print axioms marked_score_at
#print axioms weighted_first_moment_at
#print axioms interchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaDetectorFubini
