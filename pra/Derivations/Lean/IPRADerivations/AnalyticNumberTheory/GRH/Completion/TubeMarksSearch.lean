import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksLines

/-!
# A left abscissa and a half-height at distance `e/S` from every root of a list

The rectangle family is the one of `SideMarksLines`: real part between `L/S` and `2`, imaginary part
between `−U/S` and `U/S`, in the chart anchored at `J`. A Gaussian rational `r` has raw denominator
`D = rawDen r`, real part `(x − x⁻)/D` (`x = realPositive J r`, `x⁻ = realNegative r`) and imaginary
part `(y − y⁻)/D` (`y = imagPositive r`, `y⁻ = imagNegative r`).

`SideMarksLines` selects sides that no root lies on exactly. Here the sides are selected so that
every root of the list is at distance at least `δ = e/S` from the side LINE. The distance is
measured on the mesh `S`; for a prescribed rational `δ = e/f` and a rectangle on a mesh `S₀`, use the
mesh `S = S₀ · f` (numerators `L₀ · f`, `U₀ · f`).

* `near a b c` is a term that is zero exactly when `|a − b| < c` (`near_bounds`), and
  `apart a b c` is the formula `a + c ≤ b ∨ b + c ≤ a`, that is, `|a − b| ≥ c`
  (`apart_of_not_near`).
* `leftTube J S l e r`: the real part of `r` is at distance `≥ e/S` from `l/S`
  (`|l·D + S·x⁻ − S·x| ≥ e·D`).
* `rightTube J S e r`: the real part of `r` is at distance `≥ e/S` from `2`.
* `bottomTube S u e r`, `topTube S u e r`: the imaginary part of `r` is at distance `≥ e/S` from
  `−u/S`, from `u/S`.

The candidates are spaced `2e` mesh steps (`2δ`) apart: `L + 2e·a` and `U + 2e·a`, `0 ≤ a ≤ M`,
`M = length R`. A root is at distance `< δ` from at most one candidate left line, and from at most
one of the pairs of lines `Im = ±(U + 2e·a)/S` (two candidates `a < a'` in the mixed case would give
`(U + 2e·a) + (U + 2e·a') < 2e`, but `a' ≥ 1`). By the pigeonhole search `SideMarksSearch.mark`, one
of the `M + 1` candidates is at distance `≥ δ` from all `M` roots:

* `tubeLeftSide J S L e R = L + 2e · tubeLeftMark J S L e R`, with
  `L ≤ tubeLeftSide ≤ L + 2e · length R` (`left_side_range`), and every entry of `R` satisfies
  `leftTube` at this side (`left_tube`);
* `tubeHeightSide S U e R = U + 2e · tubeHeightMark S U e R`, with
  `U ≤ tubeHeightSide ≤ U + 2e · length R` (`height_side_range`), and every entry of `R` satisfies
  `bottomTube` and `topTube` at this height (`height_tube`);
* `tube_mark`: the three statements for an entry `R_k`, `k < length R`.

All statements are derivations in an arbitrary context for arbitrary terms; they have no hypothesis
besides `k < length R`. Not proved here: nothing about the fixed right side `Re = 2` (`rightTube` is
only defined; no choice of the marks controls it), and no relation between `e/S` and the width
available for the `M + 1` candidates (the caller chooses `e`, `S`, `L`, `U`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalL1 (rawDen subst_rawDen)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open SideMarksSearch (mark subst_mark mark_in_range mark_away)
open SideMarksLines (subst_realPositive subst_realNegative subst_imagPositive subst_imagNegative)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev v (t : PTm n) : Groth (Q Γ) := Groth.ι (Q.mk Γ t)

/-! ## Distance tests for natural numbers -/

/-- Zero exactly when `|a − b| < c`. -/
def near (a b c : PTm n) : PTm n := monus (succ b) (a+c)+monus (succ a) (b+c)

/-- `|a − b| ≥ c`. -/
def apart (a b c : PTm n) : Fm PTm n := le (a+c) b ⋎ le (b+c) a

ipra_subst near [ConciseIPRA.PTm.subst_succ]
ipra_subst apart

/-- If the test is zero, `b < a + c` and `a < b + c`. -/
theorem near_bounds {a b c : PTm n} (h : Γ ⊢[PRAAx] near a b c ≐ zero) :
    Γ ⊢[PRAAx] lt b (a+c) ⋏ lt a (b+c) :=
  .andI (Common.add_eq_zero_left h) (Common.add_eq_zero_right h)

/-- If the test is not zero, `|a − b| ≥ c`. -/
theorem apart_of_not_near {a b c : PTm n} (h : Γ ⊢[PRAAx] neg (near a b c ≐ zero)) :
    Γ ⊢[PRAAx] apart a b c := by
  refine .orE (lt_or_le b (a+c)) ?_ (.orI₁ Prf.hyp0)
  refine .orE (lt_or_le a (b+c)) ?_ (.orI₂ Prf.hyp0)
  have h1 : lt a (b+c) :: lt b (a+c) :: Γ ⊢[PRAAx] monus (succ b) (a+c) ≐ zero := Prf.hyp1
  have h2 : lt a (b+c) :: lt b (a+c) :: Γ ⊢[PRAAx] monus (succ a) (b+c) ≐ zero := Prf.hyp0
  exact .botE _ (h.wk2.impE ((congrAdd h1 h2).eqTrans (add_zero zero)))

/-! ## The tubes around the side lines -/

/-- Zero exactly when the real part of `r` is at distance less than `e/S` from `l/S`. -/
def leftNear (J S l e r : PTm n) : PTm n :=
  near (l*rawDen r+S*realNegative r) (S*realPositive J r) (e*rawDen r)

/-- Zero exactly when the imaginary part of `r` is at distance less than `e/S` from `−u/S` or from
`u/S`. -/
def heightNear (S u e r : PTm n) : PTm n :=
  near (S*imagNegative r) (u*rawDen r+S*imagPositive r) (e*rawDen r)*
    near (S*imagPositive r) (u*rawDen r+S*imagNegative r) (e*rawDen r)

/-- The real part of `r` is at distance at least `e/S` from `l/S`. -/
def leftTube (J S l e r : PTm n) : Fm PTm n :=
  apart (l*rawDen r+S*realNegative r) (S*realPositive J r) (e*rawDen r)

/-- The real part of `r` is at distance at least `e/S` from `2`. -/
def rightTube (J S e r : PTm n) : Fm PTm n :=
  apart ((S+S)*rawDen r+S*realNegative r) (S*realPositive J r) (e*rawDen r)

/-- The imaginary part of `r` is at distance at least `e/S` from `−u/S`. -/
def bottomTube (S u e r : PTm n) : Fm PTm n :=
  apart (S*imagNegative r) (u*rawDen r+S*imagPositive r) (e*rawDen r)

/-- The imaginary part of `r` is at distance at least `e/S` from `u/S`. -/
def topTube (S u e r : PTm n) : Fm PTm n :=
  apart (S*imagPositive r) (u*rawDen r+S*imagNegative r) (e*rawDen r)

ipra_subst leftNear
ipra_subst heightNear
ipra_subst leftTube
ipra_subst rightTube
ipra_subst bottomTube
ipra_subst topTube

/-! ## A root is near at most one candidate -/

private theorem same_clash (L e D P Q i j : PTm n) (hij : Γ ⊢[PRAAx] lt i j)
    (h1 : Γ ⊢[PRAAx] lt Q ((L+(e+e)*i)*D+P+e*D))
    (h2 : Γ ⊢[PRAAx] lt ((L+(e+e)*j)*D+P) (Q+e*D)) : Γ ⊢[PRAAx] Fm.bot := by
  have bad : Γ ⊢[PRAAx] le one zero := by
    ipra_le (sl h1 + sl h2 + (v e + v e) * v D * sl hij + 1)
  exact lt_irrefl zero _ bad

private theorem cross_clash (U e D P Q i j : PTm n) (hij : Γ ⊢[PRAAx] lt i j)
    (h1 : Γ ⊢[PRAAx] lt ((U+(e+e)*i)*D+P) (Q+e*D))
    (h2 : Γ ⊢[PRAAx] lt ((U+(e+e)*j)*D+Q) (P+e*D)) : Γ ⊢[PRAAx] Fm.bot := by
  have bad : Γ ⊢[PRAAx] le one zero := by
    ipra_le (sl h1 + sl h2 + (v e + v e) * v D * sl hij + v U * v D * 2 +
      (v e + v e) * v D * v i * 2 + 1)
  exact lt_irrefl zero _ bad

private theorem left_clash (J S L e r i j : PTm n) (h : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] leftNear J S (L+(e+e)*i) e r ≐ zero)
    (hj : Γ ⊢[PRAAx] leftNear J S (L+(e+e)*j) e r ≐ zero) : Γ ⊢[PRAAx] Fm.bot :=
  same_clash L e (rawDen r) (S*realNegative r) (S*realPositive J r) i j h
    (near_bounds hi).andE₁ (near_bounds hj).andE₂

private theorem height_clash (S U e r i j : PTm n) (h : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] heightNear S (U+(e+e)*i) e r ≐ zero)
    (hj : Γ ⊢[PRAAx] heightNear S (U+(e+e)*j) e r ≐ zero) : Γ ⊢[PRAAx] Fm.bot :=
  .orE (zero_or_zero_of_mul hi)
    (.orE (zero_or_zero_of_mul hj).wk
      (same_clash U e (rawDen r) (S*imagPositive r) (S*imagNegative r) i j h.wk2
        (near_bounds Prf.hyp1).andE₂ (near_bounds Prf.hyp0).andE₁)
      (cross_clash U e (rawDen r) (S*imagPositive r) (S*imagNegative r) i j h.wk2
        (near_bounds Prf.hyp1).andE₁ (near_bounds Prf.hyp0).andE₁))
    (.orE (zero_or_zero_of_mul hj).wk
      (cross_clash U e (rawDen r) (S*imagNegative r) (S*imagPositive r) i j h.wk2
        (near_bounds Prf.hyp1).andE₁ (near_bounds Prf.hyp0).andE₁)
      (same_clash U e (rawDen r) (S*imagNegative r) (S*imagPositive r) i j h.wk2
        (near_bounds Prf.hyp1).andE₂ (near_bounds Prf.hyp0).andE₁))

/-! ## The search programs -/

/-- The datum of the search for the left side. -/
def leftData (J S L e R : PTm n) : PTm n := pairT (pairT J S) (pairT (pairT L e) R)

/-- The datum of the search for the half-height. -/
def heightData (S U e R : PTm n) : PTm n := pairT S (pairT (pairT U e) R)

ipra_subst leftData
ipra_subst heightData

private def leftBody : PTm 2 :=
  let d := fstT (var 1)
  leftNear (fstT (fstT d)) (sndT (fstT d))
    (fstT (fstT (sndT d))+(sndT (fstT (sndT d))+sndT (fstT (sndT d)))*sndT (var 1))
    (sndT (fstT (sndT d))) (entry (sndT (sndT d)) (var 0))

private def heightBody : PTm 2 :=
  let d := fstT (var 1)
  heightNear (fstT d)
    (fstT (fstT (sndT d))+(sndT (fstT (sndT d))+sndT (fstT (sndT d)))*sndT (var 1))
    (sndT (fstT (sndT d))) (entry (sndT (sndT d)) (var 0))

private theorem left_body_at (J S L e R a k : PTm n) :
    Γ ⊢[PRAAx] inst2 leftBody k (pairT (leftData J S L e R) a) ≐
      leftNear J S (L+(e+e)*a) e (entry R k) := by
  simp only [leftBody, inst2, subst_leftNear, subst_fstT, subst_sndT, subst_entry, PTm.subst_add,
    PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT (pairT J S) (pairT (pairT L e) R)) a
  ipra_congr (leftNear (var 0) (var 1) (var 2+(var 3+var 3)*var 4) (var 3)
      (entry (var 5) (var 6)) : PTm 7)
    with [p.fstE.fstE, p.fstE.sndE, p.sndE.fstE.fstE, p.sndE.fstE.sndE, snd_pair _ a, p.sndE.sndE,
      .eqRefl k]
    using [leftData, subst_leftNear]

private theorem height_body_at (S U e R a k : PTm n) :
    Γ ⊢[PRAAx] inst2 heightBody k (pairT (heightData S U e R) a) ≐
      heightNear S (U+(e+e)*a) e (entry R k) := by
  simp only [heightBody, inst2, subst_heightNear, subst_fstT, subst_sndT, subst_entry,
    PTm.subst_add, PTm.subst_mul, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT S (pairT (pairT U e) R)) a
  ipra_congr (heightNear (var 0) (var 1+(var 2+var 2)*var 3) (var 2) (entry (var 4) (var 5)) : PTm 6)
    with [p.fstE, p.sndE.fstE.fstE, p.sndE.fstE.sndE, snd_pair _ a, p.sndE.sndE, .eqRefl k]
    using [heightData, subst_heightNear]

private theorem left_sep (J S L e R i j k : PTm n) :
    Γ ⊢[PRAAx] lt i j ⟶ (inst2 leftBody k (pairT (leftData J S L e R) i) ≐ zero) ⟶
      (inst2 leftBody k (pairT (leftData J S L e R) j) ≐ zero) ⟶ Fm.bot :=
  .impI (.impI (.impI (left_clash J S L e (entry R k) i j Prf.hyp2
    ((left_body_at J S L e R i k).eqSymm.eqTrans Prf.hyp1)
    ((left_body_at J S L e R j k).eqSymm.eqTrans Prf.hyp0))))

private theorem height_sep (S U e R i j k : PTm n) :
    Γ ⊢[PRAAx] lt i j ⟶ (inst2 heightBody k (pairT (heightData S U e R) i) ≐ zero) ⟶
      (inst2 heightBody k (pairT (heightData S U e R) j) ≐ zero) ⟶ Fm.bot :=
  .impI (.impI (.impI (height_clash S U e (entry R k) i j Prf.hyp2
    ((height_body_at S U e R i k).eqSymm.eqTrans Prf.hyp1)
    ((height_body_at S U e R j k).eqSymm.eqTrans Prf.hyp0))))

/-! ## The marks -/

/-- The first `a ≤ length R` such that every entry of `R` has real part at distance at least `e/S`
from `(L + 2e·a)/S`. -/
def tubeLeftMark (J S L e R : PTm n) : PTm n := mark leftBody (length R) (leftData J S L e R)

/-- The first `a ≤ length R` such that every entry of `R` has imaginary part at distance at least
`e/S` from `±(U + 2e·a)/S`. -/
def tubeHeightMark (S U e R : PTm n) : PTm n := mark heightBody (length R) (heightData S U e R)

ipra_subst tubeLeftMark [subst_mark, subst_length]
ipra_subst tubeHeightMark [subst_mark, subst_length]

/-- The selected numerator of the left abscissa. -/
def tubeLeftSide (J S L e R : PTm n) : PTm n := L+(e+e)*tubeLeftMark J S L e R

/-- The selected numerator of the half-height. -/
def tubeHeightSide (S U e R : PTm n) : PTm n := U+(e+e)*tubeHeightMark S U e R

ipra_subst tubeLeftSide
ipra_subst tubeHeightSide

theorem left_mark_le (J S L e R : PTm n) : Γ ⊢[PRAAx] le (tubeLeftMark J S L e R) (length R) :=
  mark_in_range leftBody (length R) (leftData J S L e R) (left_sep J S L e R)

theorem height_mark_le (S U e R : PTm n) : Γ ⊢[PRAAx] le (tubeHeightMark S U e R) (length R) :=
  mark_in_range heightBody (length R) (heightData S U e R) (height_sep S U e R)

/-- The selected left numerator is one of `L, L + 2e, …, L + 2e · length R`. -/
theorem left_side_range (J S L e R : PTm n) :
    Γ ⊢[PRAAx] le L (tubeLeftSide J S L e R) ⋏ le (tubeLeftSide J S L e R) (L+(e+e)*length R) :=
  .andI (le_add_right L _) (add_le_add_left L (mul_le_mul_left (e+e) (left_mark_le J S L e R)))

/-- The selected height numerator is one of `U, U + 2e, …, U + 2e · length R`. -/
theorem height_side_range (S U e R : PTm n) :
    Γ ⊢[PRAAx] le U (tubeHeightSide S U e R) ⋏ le (tubeHeightSide S U e R) (U+(e+e)*length R) :=
  .andI (le_add_right U _) (add_le_add_left U (mul_le_mul_left (e+e) (height_mark_le S U e R)))

/-- Every entry of the list has real part at distance at least `e/S` from `tubeLeftSide / S`. -/
theorem left_tube (J S L e R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] leftTube J S (tubeLeftSide J S L e R) e (entry R k) :=
  apart_of_not_near (.impI
    ((mark_away leftBody (length R) (leftData J S L e R) k (left_sep J S L e R) hk).wk.impE
      ((left_body_at J S L e R (tubeLeftMark J S L e R) k).eqTrans Prf.hyp0)))

/-- Every entry of the list has imaginary part at distance at least `e/S` from
`−tubeHeightSide / S` and from `tubeHeightSide / S`. -/
theorem height_tube (S U e R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] bottomTube S (tubeHeightSide S U e R) e (entry R k) ⋏
      topTube S (tubeHeightSide S U e R) e (entry R k) := by
  have away := mark_away heightBody (length R) (heightData S U e R) k (height_sep S U e R) hk
  have body := height_body_at (Γ := Γ) S U e R (tubeHeightMark S U e R) k
  exact .andI
    (apart_of_not_near (.impI (away.wk.impE (body.wk.eqTrans (mul_eq_zero_of_left Prf.hyp0)))))
    (apart_of_not_near (.impI (away.wk.impE (body.wk.eqTrans (mul_eq_zero_of_right Prf.hyp0)))))

/-- **The tube marks.** Among `length R + 1` candidate left abscissae and `length R + 1` candidate
half-heights, spaced `2e/S` apart, the bounded searches select a left abscissa and a half-height
such that the real part of every entry of `R` is at distance at least `e/S` from the left abscissa
and its imaginary part is at distance at least `e/S` from plus and minus the half-height. -/
theorem tube_mark (J S L U e R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] leftTube J S (tubeLeftSide J S L e R) e (entry R k) ⋏
      (bottomTube S (tubeHeightSide S U e R) e (entry R k) ⋏
        topTube S (tubeHeightSide S U e R) e (entry R k)) :=
  .andI (left_tube J S L e R k hk) (height_tube S U e R k hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksSearch
