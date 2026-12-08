import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotColumnRaw

/-!
# One column of a border layout at an arbitrary large radix

Let column `j` of a parent filling `A` and of a child filling `A'` be in border layout
(`SourceCoefficientReductionPivotLayout.borderColumn A A' R p w u N j`), and let the radix be
`succ T` with `heightAt p j ≤ T`. Write `ω x` for the row projection
`degreeRowProjection (succ T) x N u (exponentRadix p)` of a degree `x`.

Statements, for arbitrary terms in an arbitrary context:

* `column_support_counts`: a degree with a nonzero coefficient in the parent column is represented
  by the label histogram `columnCounts` of its word, of total multiplicity the height of the column;
* `column_projection_le`: its row projection is at most `upperAtom p w j`;
* `column_top_split`: if its row projection is `upperAtom p w j`, the degree is at least
  `topAtom (succ T) p w u j` and the coefficient is the coefficient of the child column at the
  degree with that exponent removed;
* `column_top_lift`: for a degree `x'` with a nonzero coefficient in the child column, the
  coefficient of the parent column at `x' + topAtom (succ T) p w u j` is that coefficient, and the
  row projection of that degree is `upperAtom p w j`.

If the interlacing word does not shorten the column, parent and child have the same coefficients
and both atoms are zero. If it does, the restored row is the last row of the parent column and the
statements are the single-minor statements of `SourceCoefficientReductionPivotColumnRaw`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotColumn

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open SourceCoefficientReductionMinorCongruence (cellsEqual rowCellsEqual subst_cellsEqual)
open SourceCoefficientReductionPivotColumnRaw
  (rawCoefficient raw_coefficient_congr raw_block_congr raw_counts raw_absent_projection
    raw_top_projection_le raw_top_split raw_top_lift)
open SourceCoefficientReductionPivotDigits (projection_congr)
open SourceCoefficientReductionPivotLayout (borderColumn rowLabelsBelow subst_rowLabelsBelow)
open SourceCoefficientReductionPivotPrefix (columnCoefficient subst_columnCoefficient topAtom)
open TerminalBorderingColumns
  (columnCount heightAt removed removed_le_one shorterHeight shorter_height_balance exponentRadix)
open TerminalBorderingProjectedExponent (upperAtom)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingKronecker (substitutedExponent totalDegree labelCounts subst_labelCounts)
open TerminalFillingMinorSupport (coefficientWord subst_coefficientWord)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord)
open TerminalFillingRowProjection (rowAbsent subst_rowAbsent degreeRowProjection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Transport along an equation of the dimension -/

private theorem paired_congr (E R : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m')
    (hp : Γ ⊢[PRAAx] pairedPrefix E R m) : Γ ⊢[PRAAx] pairedPrefix E R m' := by
  ipra_eqSubsts (pairedPrefix (var 0) (var 1) (var 2) : Fm PTm 3) with [.eqRefl E, .eqRefl R, h] from hp
    using [subst_pairedPrefix]

private theorem distinct_congr (R : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m')
    (hp : Γ ⊢[PRAAx] distinct R m) : Γ ⊢[PRAAx] distinct R m' := by
  ipra_eqSubsts (distinct (var 0) (var 1) : Fm PTm 2) with [.eqRefl R, h] from hp using [subst_distinct]

private theorem below_congr (R N : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m')
    (hp : Γ ⊢[PRAAx] rowLabelsBelow R m N) : Γ ⊢[PRAAx] rowLabelsBelow R m' N := by
  ipra_eqSubsts (rowLabelsBelow (var 0) (var 1) (var 2) : Fm PTm 3) with [.eqRefl R, h, .eqRefl N] from hp
    using [subst_rowLabelsBelow]

private theorem absent_congr (R u : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m')
    (hp : Γ ⊢[PRAAx] rowAbsent R m u) : Γ ⊢[PRAAx] rowAbsent R m' u := by
  ipra_eqSubsts (rowAbsent (var 0) (var 1) (var 2) : Fm PTm 3) with [.eqRefl R, h, .eqRefl u] from hp
    using [subst_rowAbsent]

/-- Two label matrices that pair the same row list with the column ordinals have equal cells on the
smaller block. -/
private theorem cells_equal_of_paired (E E' R m k : PTm n) (hp : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hp' : Γ ⊢[PRAAx] pairedPrefix E' R k) (hk : Γ ⊢[PRAAx] le k m) : Γ ⊢[PRAAx] cellsEqual E E' k := by
  unfold cellsEqual rowCellsEqual
  ipra_enter [hr, hj] with [hp, hp', hk] using [subst_pairedPrefix]
  exact (paired_prefix_at _ _ _ (var 1) (var 0) hp (lt_of_lt_of_le hr hk) (lt_of_lt_of_le hj hk)).eqTrans
    (paired_prefix_at _ _ _ (var 1) (var 0) hp' hr hj).eqSymm

theorem column_coefficient_congr (c b : PTm n) {x x' : PTm n} (h : Γ ⊢[PRAAx] x ≐ x') :
    Γ ⊢[PRAAx] columnCoefficient c b x ≐ columnCoefficient c b x' := by
  ipra_congr (columnCoefficient (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c, .eqRefl b, h]
    using [subst_columnCoefficient]

private theorem removed_cases (p w j : PTm n) :
    Γ ⊢[PRAAx] (removed p w j ≐ zero) ⋎ (removed p w j ≐ one) :=
  .orE (zero_or_succ (removed p w j)) (.orI₁ Prf.hyp0)
    (.orI₂ (le_antisymm (removed_le_one p w j) (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))))

private theorem radix_two (p : PTm n) : Γ ⊢[PRAAx] le two (exponentRadix p) :=
  Common.succ_le_succ (Common.succ_le_succ (zero_le (columnCount p)))

/-! ## The label histogram of a supported degree -/

/-- The label histogram of the word that the support search finds for the degree `x` of a filling
column `c`. -/
def columnCounts (c b N x : PTm n) : PTm n :=
  labelCounts (selectedLabelWord (fstT c) (sndT c) (wordCode (sndT c) (coefficientWord (fstT c) b (sndT c) x))
    (sndT c)) b (sndT c) N

ipra_subst columnCounts [subst_labelCounts, subst_selectedLabelWord, subst_wordCode, subst_coefficientWord,
  subst_fstT, subst_sndT]

/-- A degree with a nonzero coefficient in the parent column is represented by the label histogram
of its word, of total multiplicity the height of the column. -/
theorem column_support_counts (A A' R p w u N T j x : PTm n)
    (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j)
    (support : Γ ⊢[PRAAx] neg (columnCoefficient (entry A j) (succ T) x ≐ qzero)) :
    Γ ⊢[PRAAx] (substitutedExponent (columnCounts (entry A j) (succ T) N x) (succ T) N ≐ x) ⋏
      (totalDegree (columnCounts (entry A j) (succ T) N x) N ≐ heightAt p j) := by
  have height : Γ ⊢[PRAAx] sndT (entry A j) ≐ heightAt p j := col.andE₁.andE₁
  have counts := raw_counts (fstT (entry A j)) (entry R j) (sndT (entry A j)) T N x
    (paired_congr _ _ height.eqSymm col.andE₁.andE₂.andE₁)
    (below_congr _ _ height.eqSymm col.andE₂.andE₂.andE₂) support
  exact counts.andE₁.andI (counts.andE₂.eqTrans height)

/-! ## A column that the word does not shorten -/

section Kept

variable (A A' R p w u N T j : PTm n)

private theorem kept_height (chosen : Γ ⊢[PRAAx] removed p w j ≐ zero) :
    Γ ⊢[PRAAx] heightAt p j ≐ shorterHeight p w j :=
  (shorter_height_balance p w j).eqSymm.eqTrans ((congrAdd (.eqRefl _) chosen).eqTrans (add_zero _))

private theorem kept_same (x : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ zero) :
    Γ ⊢[PRAAx] (columnCoefficient (entry A j) (succ T) x ≐
        rawCoefficient (fstT (entry A j)) (succ T) (shorterHeight p w j) x) ⋏
      (columnCoefficient (entry A j) (succ T) x ≐ columnCoefficient (entry A' j) (succ T) x) := by
  let E := fstT (entry A j)
  let E' := fstT (entry A' j)
  let s := shorterHeight p w j
  have height := kept_height p w j chosen
  have parent : Γ ⊢[PRAAx] sndT (entry A j) ≐ s := col.andE₁.andE₁.eqTrans height
  have paired := paired_congr E (entry R j) height col.andE₁.andE₂.andE₁
  have cells := cells_equal_of_paired E E' (entry R j) s s paired col.andE₂.andE₂.andE₁ (le_refl s)
  have first : Γ ⊢[PRAAx] columnCoefficient (entry A j) (succ T) x ≐ rawCoefficient E (succ T) s x :=
    raw_coefficient_congr E (succ T) parent (.eqRefl x)
  exact first.andI (first.eqTrans ((raw_block_congr E E' (succ T) s x cells).eqTrans
    (raw_coefficient_congr E' (succ T) col.andE₂.andE₁.eqSymm (.eqRefl x))))

private theorem kept_projection (x : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j)
    (radix : Γ ⊢[PRAAx] le (heightAt p j) T) (chosen : Γ ⊢[PRAAx] removed p w j ≐ zero)
    (support : Γ ⊢[PRAAx] neg (columnCoefficient (entry A j) (succ T) x ≐ qzero)) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) x N u (exponentRadix p) ≐ zero := by
  let E := fstT (entry A j)
  let s := shorterHeight p w j
  have height := kept_height p w j chosen
  have same := kept_same A A' R p w u N T j x col chosen
  have supportRaw : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) s x ≐ qzero) :=
    .impI (.impE support.wk (same.andE₁.wk.eqTrans Prf.hyp0))
  exact raw_absent_projection E (entry R j) s T N u (exponentRadix p) x
    (paired_congr E (entry R j) height col.andE₁.andE₂.andE₁)
    (below_congr (entry R j) N height col.andE₂.andE₂.andE₂)
    (le_congr height (.eqRefl _) radix)
    (absent_congr (entry R j) u height (.impE col.andE₁.andE₂.andE₂.andE₂.andE₁ chosen)) supportRaw

end Kept

/-! ## A column that the word shortens -/

section Restored

variable (A A' R p w u N T j : PTm n)

private theorem restored_height (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] heightAt p j ≐ succ (shorterHeight p w j) :=
  (shorter_height_balance p w j).eqSymm.eqTrans
    ((congrAdd (.eqRefl _) chosen).eqTrans (succ_eq_add_one _).eqSymm)

private theorem restored_parent (x : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] columnCoefficient (entry A j) (succ T) x ≐
      rawCoefficient (fstT (entry A j)) (succ T) (succ (shorterHeight p w j)) x :=
  raw_coefficient_congr (fstT (entry A j)) (succ T)
    (col.andE₁.andE₁.eqTrans (restored_height p w j chosen)) (.eqRefl x)

private theorem restored_child (y : PTm n) (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j)
    (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] rawCoefficient (fstT (entry A j)) (succ T) (shorterHeight p w j) y ≐
      columnCoefficient (entry A' j) (succ T) y := by
  let E := fstT (entry A j)
  let E' := fstT (entry A' j)
  let s := shorterHeight p w j
  have paired := paired_congr E (entry R j) (restored_height p w j chosen) col.andE₁.andE₂.andE₁
  have cells := cells_equal_of_paired E E' (entry R j) (succ s) s paired col.andE₂.andE₂.andE₁
    (le_succ_self s)
  exact (raw_block_congr E E' (succ T) s y cells).eqTrans
    (raw_coefficient_congr E' (succ T) col.andE₂.andE₁.eqSymm (.eqRefl y))

private theorem restored_top (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] topAtom (succ T) p w u j ≐ pw (succ T) (pairT u (shorterHeight p w j)) :=
  (congrMul chosen (.eqRefl _)).eqTrans (one_mul _)

private theorem restored_upper (chosen : Γ ⊢[PRAAx] removed p w j ≐ one) :
    Γ ⊢[PRAAx] upperAtom p w j ≐ pw (exponentRadix p) (shorterHeight p w j) :=
  (congrMul chosen (.eqRefl _)).eqTrans (one_mul _)

end Restored

/-! ## The three statements about the row projection -/

/-- The row projection of a degree with a nonzero coefficient in the parent column is at most the
upper atom of the column. -/
theorem column_projection_le (A A' R p w u N T j x : PTm n)
    (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j) (radix : Γ ⊢[PRAAx] le (heightAt p j) T)
    (support : Γ ⊢[PRAAx] neg (columnCoefficient (entry A j) (succ T) x ≐ qzero)) :
    Γ ⊢[PRAAx] le (degreeRowProjection (succ T) x N u (exponentRadix p)) (upperAtom p w j) := by
  refine .orE (removed_cases p w j) ?_ ?_
  · exact Common.le_of_eq_zero (kept_projection A A' R p w u N T j x col.wk radix.wk Prf.hyp0 support.wk)
  · let E := fstT (entry A j)
    let s := shorterHeight p w j
    have chosen : (removed p w j ≐ one) :: Γ ⊢[PRAAx] removed p w j ≐ one := Prf.hyp0
    have height := restored_height p w j chosen
    have supportRaw : (removed p w j ≐ one) :: Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) (succ s) x ≐ qzero) :=
      .impI (.impE support.wk.wk ((restored_parent A A' R p w u N T j x col.wk chosen).wk.eqTrans Prf.hyp0))
    exact le_congr (.eqRefl _) (restored_upper p w j chosen).eqSymm
      (raw_top_projection_le E (entry R j) s T N u (exponentRadix p) x
        (paired_congr E (entry R j) height col.wk.andE₁.andE₂.andE₁)
        (distinct_congr (entry R j) height col.wk.andE₁.andE₂.andE₂.andE₁)
        (below_congr (entry R j) N height col.wk.andE₂.andE₂.andE₂)
        (le_congr height (.eqRefl _) radix.wk)
        (.impE col.wk.andE₁.andE₂.andE₂.andE₂.andE₂ chosen) (radix_two p) supportRaw)

/-- At the top row projection the degree contains the exponent of the restored box, and the
coefficient of the parent column is the coefficient of the child column at the remaining degree. -/
theorem column_top_split (A A' R p w u N T j x : PTm n)
    (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j) (radix : Γ ⊢[PRAAx] le (heightAt p j) T)
    (support : Γ ⊢[PRAAx] neg (columnCoefficient (entry A j) (succ T) x ≐ qzero))
    (top : Γ ⊢[PRAAx] degreeRowProjection (succ T) x N u (exponentRadix p) ≐ upperAtom p w j) :
    Γ ⊢[PRAAx] le (topAtom (succ T) p w u j) x ⋏
      (columnCoefficient (entry A j) (succ T) x ≐
        columnCoefficient (entry A' j) (succ T) (monus x (topAtom (succ T) p w u j))) := by
  refine .orE (removed_cases p w j) ?_ ?_
  · have chosen : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] removed p w j ≐ zero := Prf.hyp0
    have atom : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] topAtom (succ T) p w u j ≐ zero :=
      mul_eq_zero_of_left chosen
    have rest : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] monus x (topAtom (succ T) p w u j) ≐ x :=
      (congrMonus (.eqRefl x) atom).eqTrans (monus_zero x)
    exact (le_congr atom.eqSymm (.eqRefl x) (zero_le x)).andI
      ((kept_same A A' R p w u N T j x col.wk chosen).andE₂.eqTrans
        (column_coefficient_congr (entry A' j) (succ T) rest.eqSymm))
  · let E := fstT (entry A j)
    let s := shorterHeight p w j
    have chosen : (removed p w j ≐ one) :: Γ ⊢[PRAAx] removed p w j ≐ one := Prf.hyp0
    have height := restored_height p w j chosen
    have atom := restored_top p w u T j chosen
    have supportRaw : (removed p w j ≐ one) :: Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) (succ s) x ≐ qzero) :=
      .impI (.impE support.wk.wk ((restored_parent A A' R p w u N T j x col.wk chosen).wk.eqTrans Prf.hyp0))
    have split := raw_top_split E (entry R j) s T N u (exponentRadix p) x
      (paired_congr E (entry R j) height col.wk.andE₁.andE₂.andE₁)
      (distinct_congr (entry R j) height col.wk.andE₁.andE₂.andE₂.andE₁)
      (below_congr (entry R j) N height col.wk.andE₂.andE₂.andE₂)
      (le_congr height (.eqRefl _) radix.wk)
      (.impE col.wk.andE₁.andE₂.andE₂.andE₂.andE₂ chosen) (radix_two p) supportRaw
      (top.wk.eqTrans (restored_upper p w j chosen))
    exact (le_congr atom.eqSymm (.eqRefl x) split.andE₁).andI
      ((restored_parent A A' R p w u N T j x col.wk chosen).eqTrans (split.andE₂.eqTrans
        ((restored_child A A' R p w u N T j _ col.wk chosen).eqTrans
          (column_coefficient_congr (entry A' j) (succ T) (congrMonus (.eqRefl x) atom.eqSymm)))))

/-- A degree with a nonzero coefficient in the child column lifts to the parent column by adding
the exponent of the restored box: the coefficients agree and the row projection of the lifted
degree is the upper atom of the column. -/
theorem column_top_lift (A A' R p w u N T j x' : PTm n)
    (col : Γ ⊢[PRAAx] borderColumn A A' R p w u N j) (radix : Γ ⊢[PRAAx] le (heightAt p j) T)
    (support : Γ ⊢[PRAAx] neg (columnCoefficient (entry A' j) (succ T) x' ≐ qzero)) :
    Γ ⊢[PRAAx] (columnCoefficient (entry A j) (succ T) (x' + topAtom (succ T) p w u j) ≐
        columnCoefficient (entry A' j) (succ T) x') ⋏
      (degreeRowProjection (succ T) (x' + topAtom (succ T) p w u j) N u (exponentRadix p) ≐
        upperAtom p w j) := by
  refine .orE (removed_cases p w j) ?_ ?_
  · have chosen : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] removed p w j ≐ zero := Prf.hyp0
    have atom : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] topAtom (succ T) p w u j ≐ zero :=
      mul_eq_zero_of_left chosen
    have upper : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] upperAtom p w j ≐ zero :=
      mul_eq_zero_of_left chosen
    have lifted : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] x' + topAtom (succ T) p w u j ≐ x' :=
      (congrAdd (.eqRefl x') atom).eqTrans (add_zero x')
    have same := (kept_same A A' R p w u N T j x' col.wk chosen).andE₂
    have supportParent : (removed p w j ≐ zero) :: Γ ⊢[PRAAx]
        neg (columnCoefficient (entry A j) (succ T) x' ≐ qzero) :=
      .impI (.impE support.wk.wk (same.wk.eqSymm.eqTrans Prf.hyp0))
    exact ((column_coefficient_congr (entry A j) (succ T) lifted).eqTrans same).andI
      ((projection_congr (succ T) N u (exponentRadix p) lifted).eqTrans
        ((kept_projection A A' R p w u N T j x' col.wk radix.wk chosen supportParent).eqTrans upper.eqSymm))
  · let E := fstT (entry A j)
    let s := shorterHeight p w j
    have chosen : (removed p w j ≐ one) :: Γ ⊢[PRAAx] removed p w j ≐ one := Prf.hyp0
    have height := restored_height p w j chosen
    have atom := restored_top p w u T j chosen
    have lifted : (removed p w j ≐ one) :: Γ ⊢[PRAAx]
        x' + topAtom (succ T) p w u j ≐ x' + pw (succ T) (pairT u s) := congrAdd (.eqRefl x') atom
    have supportRaw : (removed p w j ≐ one) :: Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) s x' ≐ qzero) :=
      .impI (.impE support.wk.wk ((restored_child A A' R p w u N T j x' col.wk chosen).wk.eqSymm.eqTrans
        Prf.hyp0))
    have lift := raw_top_lift E (entry R j) s T N u (exponentRadix p) x'
      (paired_congr E (entry R j) height col.wk.andE₁.andE₂.andE₁)
      (distinct_congr (entry R j) height col.wk.andE₁.andE₂.andE₂.andE₁)
      (below_congr (entry R j) N height col.wk.andE₂.andE₂.andE₂)
      (le_congr height (.eqRefl _) radix.wk)
      (.impE col.wk.andE₁.andE₂.andE₂.andE₂.andE₂ chosen) supportRaw
    exact ((column_coefficient_congr (entry A j) (succ T) lifted).eqTrans
        ((restored_parent A A' R p w u N T j _ col.wk chosen).eqTrans
          (lift.andE₁.eqTrans (restored_child A A' R p w u N T j x' col.wk chosen)))).andI
      ((projection_congr (succ T) N u (exponentRadix p) lifted).eqTrans
        (lift.andE₂.eqTrans (restored_upper p w j chosen).eqSymm))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotColumn
