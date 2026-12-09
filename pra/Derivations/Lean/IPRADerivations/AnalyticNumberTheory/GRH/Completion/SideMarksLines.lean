import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SideMarksSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare
import IPRADerivations.AnalyticNumberTheory.GoldbachEuler.CanonicalDecomposition

/-!
# A left abscissa and a half-height that no root of a list lies on

The rectangle of `RetainedRectangleRootSelection.crossingBit J S L U r` has the real part between
`L/S` and `2` and the imaginary part between `−U/S` and `U/S`. For a Gaussian rational `r` with raw
denominator `D`, real part `(x − x⁻)/D` (`x = realPositive J r`, `x⁻ = realNegative r`) and imaginary
part `(y − y⁻)/D`, the crossing bit is one exactly when the four cleared comparisons

    L·D + S·x⁻ ≤ S·x,    x ≤ 2·D + x⁻,    S·y⁻ ≤ U·D + S·y,    S·y ≤ U·D + S·y⁻

hold, and `RetainedInteriorRootSquare.strictInterior` is the conjunction of the four strict
comparisons. Hence `r` is neither outside the closed rectangle nor strictly inside it exactly when
all four comparisons hold and one of them is an equality: `r` lies on a side. The three equalities
that involve a free parameter are

* `L·D + S·x⁻ = S·x`: the real part is `L/S` (`leftGap J S L r = 0`);
* `S·y⁻ = U·D + S·y` or `S·y = U·D + S·y⁻`: the imaginary part is `−U/S` or `U/S`
  (`heightGap S U r = 0`).

Since `D ≥ 1`, a root satisfies the first for at most one `L` and one of the other two for at most
one `U` (two different `U` would give `U·D + U'·D = 0` in the mixed case). With `M = length R`
roots, one of the `M + 1` numerators `L, L + 1, …, L + M` and one of the `M + 1` numerators
`U, U + 1, …, U + M` is therefore free of roots (`SideMarksSearch.mark`):

* `leftSide J S L R = L + leftMark J S L R`, with `L ≤ leftSide ≤ L + length R`
  (`left_side_range`), and no entry of `R` has real part `leftSide / S` (`left_mark_away`);
* `heightSide S U R = U + heightMark S U R`, with `U ≤ heightSide ≤ U + length R`
  (`height_side_range`), and no entry of `R` has imaginary part `± heightSide / S`
  (`height_mark_away`);
* `marked_entry_off_sides`: an entry `R_k`, `k < length R`, has crossing bit zero or is strictly
  interior for the rectangle with these two sides, provided it is not on the right side.

The fourth equality `x = 2·D + x⁻` (real part exactly `2`) involves no free parameter: the right
side of the rectangle family is fixed. A root with real part `2` and imaginary part `0` has crossing
bit one and is not strictly interior for every `L ≤ 2·S` and every `U`, so no choice of the marks
removes it. `marked_entry_off_sides` takes this as its hypothesis `right`: if the crossing bit of
the entry is one, its real part is not `2`. Nothing else is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksLines

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.AnalyticNumberTheory.CanonicalDecomposition (ad_zero ad_of_eq)
open GaussianRationalL1 (rawDen raw_den_positive subst_rawDen)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative
  strict_of_bit)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases)
open SideMarksSearch (mark subst_mark mark_in_range mark_away)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst realPositive [ComplexLogarithmRemainder.re]
ipra_subst realNegative [ComplexLogarithmRemainder.re]
ipra_subst imagPositive [ComplexLogarithmRemainder.im]
ipra_subst imagNegative [ComplexLogarithmRemainder.im]

/-- Zero exactly when the real part of `r` is `L/S`. -/
def leftGap (J S L r : PTm n) : PTm n :=
  ad (L*rawDen r+S*realNegative r) (S*realPositive J r)

/-- Zero exactly when the imaginary part of `r` is `−U/S` or `U/S`. -/
def heightGap (S U r : PTm n) : PTm n :=
  ad (S*imagNegative r) (U*rawDen r+S*imagPositive r)*
    ad (S*imagPositive r) (U*rawDen r+S*imagNegative r)

ipra_subst leftGap [ad]
ipra_subst heightGap [ad]

/-- The datum of the search for the left side. -/
def leftData (J S L R : PTm n) : PTm n := pairT (pairT J S) (pairT L R)

/-- The datum of the search for the half-height. -/
def heightData (S U R : PTm n) : PTm n := pairT S (pairT U R)

ipra_subst leftData
ipra_subst heightData

private def leftBody : PTm 2 :=
  let d := fstT (var 1)
  leftGap (fstT (fstT d)) (sndT (fstT d)) (fstT (sndT d)+sndT (var 1)) (entry (sndT (sndT d)) (var 0))

private def heightBody : PTm 2 :=
  let d := fstT (var 1)
  heightGap (fstT d) (fstT (sndT d)+sndT (var 1)) (entry (sndT (sndT d)) (var 0))

private theorem left_body_at (J S L R a k : PTm n) :
    Γ ⊢[PRAAx] inst2 leftBody k (pairT (leftData J S L R) a) ≐ leftGap J S (L+a) (entry R k) := by
  simp only [leftBody, inst2, subst_leftGap, subst_fstT, subst_sndT, subst_entry, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p : Γ ⊢[PRAAx] fstT (pairT (pairT (pairT J S) (pairT L R)) a) ≐ pairT (pairT J S) (pairT L R) :=
    fst_pair _ _
  have q : Γ ⊢[PRAAx] sndT (pairT (pairT (pairT J S) (pairT L R)) a) ≐ a := snd_pair _ _
  ipra_congr (leftGap (var 0) (var 1) (var 2+var 3) (entry (var 4) (var 5)) : PTm 6)
    with [p.fstE.fstE, p.fstE.sndE, p.sndE.fstE, q, p.sndE.sndE, .eqRefl k]
    using [leftData, subst_leftGap]

private theorem height_body_at (S U R a k : PTm n) :
    Γ ⊢[PRAAx] inst2 heightBody k (pairT (heightData S U R) a) ≐ heightGap S (U+a) (entry R k) := by
  simp only [heightBody, inst2, subst_heightGap, subst_fstT, subst_sndT, subst_entry, PTm.subst_add,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have p : Γ ⊢[PRAAx] fstT (pairT (pairT S (pairT U R)) a) ≐ pairT S (pairT U R) := fst_pair _ _
  have q : Γ ⊢[PRAAx] sndT (pairT (pairT S (pairT U R)) a) ≐ a := snd_pair _ _
  ipra_congr (heightGap (var 0) (var 1+var 2) (entry (var 3) (var 4)) : PTm 5)
    with [p.fstE, p.sndE.fstE, q, p.sndE.sndE, .eqRefl k]
    using [heightData, subst_heightGap]

/-! ## A root lies on at most one candidate line -/

private theorem candidate_lt (L i j : PTm n) (h : Γ ⊢[PRAAx] lt i j) : Γ ⊢[PRAAx] lt (L+i) (L+j) :=
  le_congr (add_succ L i) (.eqRefl _) (add_le_add_left L h)

private theorem same_absurd {A B p q : PTm n} (h : Γ ⊢[PRAAx] lt A B)
    (e₁ : Γ ⊢[PRAAx] q ≐ A+p) (e₂ : Γ ⊢[PRAAx] q ≐ B+p) : Γ ⊢[PRAAx] Fm.bot :=
  lt_irrefl B _ (lt_congr (add_right_cancel (e₁.eqSymm.eqTrans e₂)) (.eqRefl B) h)

private theorem cross_absurd {A B p q : PTm n} (h : Γ ⊢[PRAAx] lt A B)
    (e₁ : Γ ⊢[PRAAx] q ≐ A+p) (e₂ : Γ ⊢[PRAAx] p ≐ B+q) : Γ ⊢[PRAAx] Fm.bot := by
  have s : Γ ⊢[PRAAx] zero+q ≐ (A+B)+q :=
    (zero_add q).eqTrans (e₁.eqTrans ((congrAdd (.eqRefl A) e₂).eqTrans (by ipra_ring)))
  have z : Γ ⊢[PRAAx] A+B ≐ zero := (add_right_cancel s).eqSymm
  exact lt_irrefl zero _ (lt_congr (Common.add_eq_zero_left z) (Common.add_eq_zero_right z) h)

private theorem left_clash (J S L r i j : PTm n) (h : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] leftGap J S (L+i) r ≐ zero) (hj : Γ ⊢[PRAAx] leftGap J S (L+j) r ≐ zero) :
    Γ ⊢[PRAAx] Fm.bot := by
  have order : Γ ⊢[PRAAx] lt ((L+i)*rawDen r) ((L+j)*rawDen r) :=
    Order.mul_lt_mul_right (raw_den_positive r) (candidate_lt L i j h)
  have ei : Γ ⊢[PRAAx] (L+i)*rawDen r+S*realNegative r ≐ S*realPositive J r := ad_zero hi
  have ej : Γ ⊢[PRAAx] (L+j)*rawDen r+S*realNegative r ≐ S*realPositive J r := ad_zero hj
  exact same_absurd order ei.eqSymm ej.eqSymm

private theorem height_clash (S U r i j : PTm n) (h : Γ ⊢[PRAAx] lt i j)
    (hi : Γ ⊢[PRAAx] heightGap S (U+i) r ≐ zero) (hj : Γ ⊢[PRAAx] heightGap S (U+j) r ≐ zero) :
    Γ ⊢[PRAAx] Fm.bot := by
  have order : Γ ⊢[PRAAx] lt ((U+i)*rawDen r) ((U+j)*rawDen r) :=
    Order.mul_lt_mul_right (raw_den_positive r) (candidate_lt U i j h)
  have hi' : Γ ⊢[PRAAx] ad (S*imagNegative r) ((U+i)*rawDen r+S*imagPositive r)*
      ad (S*imagPositive r) ((U+i)*rawDen r+S*imagNegative r) ≐ zero := hi
  have hj' : Γ ⊢[PRAAx] ad (S*imagNegative r) ((U+j)*rawDen r+S*imagPositive r)*
      ad (S*imagPositive r) ((U+j)*rawDen r+S*imagNegative r) ≐ zero := hj
  refine .orE (zero_or_zero_of_mul hi') ?_ ?_
  · refine .orE (zero_or_zero_of_mul hj').wk ?_ ?_
    · exact same_absurd order.wk.wk (ad_zero Prf.hyp1) (ad_zero Prf.hyp0)
    · exact cross_absurd order.wk.wk (ad_zero Prf.hyp1) (ad_zero Prf.hyp0)
  · refine .orE (zero_or_zero_of_mul hj').wk ?_ ?_
    · exact cross_absurd order.wk.wk (ad_zero Prf.hyp1) (ad_zero Prf.hyp0)
    · exact same_absurd order.wk.wk (ad_zero Prf.hyp1) (ad_zero Prf.hyp0)

private theorem left_sep (J S L R i j k : PTm n) :
    Γ ⊢[PRAAx] lt i j ⟶ (inst2 leftBody k (pairT (leftData J S L R) i) ≐ zero) ⟶
      (inst2 leftBody k (pairT (leftData J S L R) j) ≐ zero) ⟶ Fm.bot := by
  refine .impI (.impI (.impI ?_))
  exact left_clash J S L (entry R k) i j Prf.hyp0.wk.wk
    ((left_body_at J S L R i k).eqSymm.eqTrans Prf.hyp1)
    ((left_body_at J S L R j k).eqSymm.eqTrans Prf.hyp0)

private theorem height_sep (S U R i j k : PTm n) :
    Γ ⊢[PRAAx] lt i j ⟶ (inst2 heightBody k (pairT (heightData S U R) i) ≐ zero) ⟶
      (inst2 heightBody k (pairT (heightData S U R) j) ≐ zero) ⟶ Fm.bot := by
  refine .impI (.impI (.impI ?_))
  exact height_clash S U (entry R k) i j Prf.hyp0.wk.wk
    ((height_body_at S U R i k).eqSymm.eqTrans Prf.hyp1)
    ((height_body_at S U R j k).eqSymm.eqTrans Prf.hyp0)

/-! ## The marks -/

/-- The first `a ≤ length R` such that no entry of `R` has real part `(L + a)/S`. -/
def leftMark (J S L R : PTm n) : PTm n := mark leftBody (length R) (leftData J S L R)

/-- The first `a ≤ length R` such that no entry of `R` has imaginary part `±(U + a)/S`. -/
def heightMark (S U R : PTm n) : PTm n := mark heightBody (length R) (heightData S U R)

ipra_subst leftMark [subst_mark, subst_length]
ipra_subst heightMark [subst_mark, subst_length]

/-- The selected numerator of the left abscissa. -/
def leftSide (J S L R : PTm n) : PTm n := L+leftMark J S L R

/-- The selected numerator of the half-height. -/
def heightSide (S U R : PTm n) : PTm n := U+heightMark S U R

ipra_subst leftSide
ipra_subst heightSide

theorem left_mark_le (J S L R : PTm n) : Γ ⊢[PRAAx] le (leftMark J S L R) (length R) :=
  mark_in_range leftBody (length R) (leftData J S L R) (left_sep J S L R)

theorem height_mark_le (S U R : PTm n) : Γ ⊢[PRAAx] le (heightMark S U R) (length R) :=
  mark_in_range heightBody (length R) (heightData S U R) (height_sep S U R)

/-- The selected left numerator is one of `L, …, L + length R`. -/
theorem left_side_range (J S L R : PTm n) :
    Γ ⊢[PRAAx] le L (leftSide J S L R) ⋏ le (leftSide J S L R) (L+length R) :=
  .andI (le_add_right L (leftMark J S L R)) (add_le_add_left L (left_mark_le J S L R))

/-- The selected height numerator is one of `U, …, U + length R`. -/
theorem height_side_range (S U R : PTm n) :
    Γ ⊢[PRAAx] le U (heightSide S U R) ⋏ le (heightSide S U R) (U+length R) :=
  .andI (le_add_right U (heightMark S U R)) (add_le_add_left U (height_mark_le S U R))

/-- No entry of the list has real part `leftSide / S`. -/
theorem left_mark_away (J S L R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] neg (leftSide J S L R*rawDen (entry R k)+S*realNegative (entry R k) ≐
      S*realPositive J (entry R k)) := by
  have away := mark_away leftBody (length R) (leftData J S L R) k (left_sep J S L R) hk
  have gap : (leftSide J S L R*rawDen (entry R k)+S*realNegative (entry R k) ≐
      S*realPositive J (entry R k)) :: Γ ⊢[PRAAx]
      leftGap J S (L+leftMark J S L R) (entry R k) ≐ zero := ad_of_eq Prf.hyp0
  exact .impI (away.wk.impE ((left_body_at J S L R (leftMark J S L R) k).eqTrans gap))

/-- No entry of the list has imaginary part `−heightSide / S` or `heightSide / S`. -/
theorem height_mark_away (S U R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R)) :
    Γ ⊢[PRAAx] neg (S*imagNegative (entry R k) ≐
        heightSide S U R*rawDen (entry R k)+S*imagPositive (entry R k)) ⋏
      neg (S*imagPositive (entry R k) ≐
        heightSide S U R*rawDen (entry R k)+S*imagNegative (entry R k)) := by
  have away := mark_away heightBody (length R) (heightData S U R) k (height_sep S U R) hk
  have body := height_body_at (Γ := Γ) S U R (heightMark S U R) k
  have lower : (S*imagNegative (entry R k) ≐
      heightSide S U R*rawDen (entry R k)+S*imagPositive (entry R k)) :: Γ ⊢[PRAAx]
      heightGap S (U+heightMark S U R) (entry R k) ≐ zero := mul_eq_zero_of_left (ad_of_eq Prf.hyp0)
  have upper : (S*imagPositive (entry R k) ≐
      heightSide S U R*rawDen (entry R k)+S*imagNegative (entry R k)) :: Γ ⊢[PRAAx]
      heightGap S (U+heightMark S U R) (entry R k) ≐ zero := mul_eq_zero_of_right (ad_of_eq Prf.hyp0)
  exact .andI (.impI (away.wk.impE (body.wk.eqTrans lower))) (.impI (away.wk.impE (body.wk.eqTrans upper)))

/-- An entry of the list that is not on the right side is outside the closed rectangle with the
selected sides or strictly inside it. -/
theorem marked_entry_off_sides (J S L U R k : PTm n) (hk : Γ ⊢[PRAAx] lt k (length R))
    (right : Γ ⊢[PRAAx] (crossingBit J S (leftSide J S L R) (heightSide S U R) (entry R k) ≐ one) ⟶
      neg (realPositive J (entry R k) ≐ two*rawDen (entry R k)+realNegative (entry R k))) :
    Γ ⊢[PRAAx] (crossingBit J S (leftSide J S L R) (heightSide S U R) (entry R k) ≐ zero) ⋎
      strictInterior J S (leftSide J S L R) (heightSide S U R) (entry R k) := by
  have heights := height_mark_away S U R k hk
  refine .orE (crossing_bit_cases J S (leftSide J S L R) (heightSide S U R) (entry R k))
    (.orI₁ Prf.hyp0) (.orI₂ ?_)
  exact strict_of_bit J S (leftSide J S L R) (heightSide S U R) (entry R k) Prf.hyp0
    (left_mark_away J S L R k hk).wk (right.wk.impE Prf.hyp0) heights.andE₁.wk heights.andE₂.wk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SideMarksLines
