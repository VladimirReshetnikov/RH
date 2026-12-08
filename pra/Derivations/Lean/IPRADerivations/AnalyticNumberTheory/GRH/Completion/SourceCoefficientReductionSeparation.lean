import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionDistinct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionRadix

/-!
# Different branches remove the eliminated row from different columns

`branch_separation` derives the closed formula
`SourceCoefficientReductionDiffer.branchSeparationFormula`: for an arbitrary profile, two
interlacing words at different positions of the enumeration differ in whether they remove a box
from some column.

The two words are different numbers below the word bound, so they differ in a digit
(`SourceCoefficientReductionRadix.eq_of_digits`). At that height the smaller digit `k` is below
the number of columns of the eliminated colour, because the larger digit is admissible. The column
that is the `k`-th such column is removed by the word with the larger digit and kept by the other.

With it, `family_no_repeats` is unconditional: in every cell of the family table, for an arbitrary
packed shape, row count and height ordinal, two members at different positions differ at a live
slot.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSeparation

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Search (mu)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel sel_spec)
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.LeastBoundedWitness (mu_le accepted_of_lt noW_of_eq)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open SourceCoefficientReductionDiffer
  (wordsDiffer removalDiffers removal_differs_intro branchSeparationFormula)
open SourceCoefficientReductionDistinct (familyDistinct family_distinct family_members_differ)
open SourceCoefficientReductionRadix (eq_of_digits)
open TerminalBorderingColumns
  (columnCount heightBound heightAt colourAt activeColour exponentRadix subst_exponentRadix exponentDigit
    subst_exponentDigit heightHit subst_heightHit heightCount subst_heightCount height_count_zero
    height_count_succ removed)
open TerminalInterlacingWords
  (interlacingCount interlacingWords interlacingFormula interlacingSyntax wordBound retained_word_bound
    retained_interlacing interlacing_words_increasing)
open TerminalSourceFamilyTable (tableSize familyAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The columns of one height and the eliminated colour -/

private def hitMask : PTm 2 := heightHit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem hit_mask_at (p h j : PTm n) :
    Γ ⊢[PRAAx] inst2 hitMask j (pairT p h) ≐ heightHit p h j := by
  simp only [hitMask, inst2, subst_heightHit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (heightHit (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p h, snd_pair p h, .eqRefl j]
    using [subst_heightHit]

private theorem height_hit_le_one (p h j : PTm n) : Γ ⊢[PRAAx] le (heightHit p h j) one := by
  unfold heightHit
  exact le_congr (.eqRefl _) (one_mul one)
    (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))

private theorem sg_of_le_one (v : PTm n) (h : Γ ⊢[PRAAx] le v one) : Γ ⊢[PRAAx] sg v ≐ v := by
  refine .orE (lt_or_eq_of_le h) ?_ ?_
  · have z : (lt v one) :: Γ ⊢[PRAAx] v ≐ zero :=
      le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)
    exact ((Common.congrSg z).eqTrans sg_zero).eqTrans z.eqSymm
  · exact ((Common.congrSg Prf.hyp0).eqTrans (sg_succ zero)).eqTrans Prf.hyp0.eqSymm

private theorem height_count_rank (p h j : PTm n) :
    Γ ⊢[PRAAx] rank hitMask j (pairT p h) ≐ heightCount p h j := by
  ipra_qfind_at j with (rank hitMask (var 0) (pairT (Syn.shift p) (Syn.shift h)) ≐
      heightCount (Syn.shift p) (Syn.shift h) (var 0)) [subst_ap2, subst_pairT, subst_heightCount]
  · exact (rank_zero hitMask (pairT p h)).eqTrans (height_count_zero p h).eqSymm
  · ipra_step [ih]
    exact (rank_succ hitMask _ _).eqTrans
      ((congrAdd ih ((sg_of_le_one _ (le_congr (hit_mask_at _ _ _).eqSymm (.eqRefl _)
        (height_hit_le_one _ _ _))).eqTrans (hit_mask_at _ _ _))).eqTrans (height_count_succ _ _ _).eqSymm)

/-- The column that is the `k`-th column of height `h` and the eliminated colour. -/
private def hitColumn (p h k : PTm n) : PTm n := sel hitMask k (columnCount p) (pairT p h)

private theorem hit_column_spec (p h k : PTm n)
    (hk : Γ ⊢[PRAAx] lt k (heightCount p h (columnCount p))) :
    Γ ⊢[PRAAx] lt (hitColumn p h k) (columnCount p) ⋏
      (neg (heightHit p h (hitColumn p h k) ≐ zero) ⋏ heightCount p h (hitColumn p h k) ≐ k) := by
  have spec := sel_spec hitMask (P := columnCount p) (p := pairT p h)
    (lt_congr (.eqRefl k) (height_count_rank p h (columnCount p)).eqSymm hk)
  refine spec.andE₁.andI (.andI (.impI ?_) ?_)
  · exact .impE spec.andE₂.andE₁.wk ((hit_mask_at p h _).wk.eqTrans Prf.hyp0)
  · exact (height_count_rank p h _).eqSymm.eqTrans spec.andE₂.andE₂

private theorem hit_colour (p h j : PTm n) (hit : Γ ⊢[PRAAx] neg (heightHit p h j ≐ zero)) :
    Γ ⊢[PRAAx] colourAt p j ≐ activeColour p := by
  refine .orE (eq_or_ne (colourAt p j) (activeColour p)) Prf.hyp0 ?_
  refine .botE _ (.impE hit.wk ?_)
  unfold heightHit
  exact mul_eq_zero_of_left (eqb_of_ne Prf.hyp0)

private theorem hit_height (p h j : PTm n) (hit : Γ ⊢[PRAAx] neg (heightHit p h j ≐ zero)) :
    Γ ⊢[PRAAx] heightAt p j ≐ h := by
  refine .orE (eq_or_ne (heightAt p j) h) Prf.hyp0 ?_
  refine .botE _ (.impE hit.wk ?_)
  unfold heightHit
  exact mul_eq_zero_of_right (eqb_of_ne Prf.hyp0)

/-- At a column of height `I + 1` and the eliminated colour, the removal bit compares the digit of
the word at position `I` with the number of earlier such columns. -/
private theorem removed_at_hit (p w I j k : PTm n)
    (colour : Γ ⊢[PRAAx] colourAt p j ≐ activeColour p)
    (hEq : Γ ⊢[PRAAx] heightAt p j ≐ succ I)
    (cnt : Γ ⊢[PRAAx] heightCount p (succ I) j ≐ k) :
    Γ ⊢[PRAAx] removed p w j ≐ sg (monus (exponentDigit p w I) k) := by
  unfold removed
  have A : Γ ⊢[PRAAx] sg (heightAt p j) * eqb (colourAt p j) (activeColour p) ≐ one :=
    (congrMul ((Common.congrSg hEq).eqTrans (sg_succ I)) (eqb_of_eq colour)).eqTrans (one_mul one)
  have idx : Γ ⊢[PRAAx] monus (heightAt p j) one ≐ I :=
    (congrMonus hEq (.eqRefl one)).eqTrans ((succ_monus_succ I zero).eqTrans (monus_zero I))
  have dig : Γ ⊢[PRAAx] exponentDigit p w (monus (heightAt p j) one) ≐ exponentDigit p w I := by
    ipra_congr (exponentDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl w, idx]
      using [subst_exponentDigit]
  have cntH : Γ ⊢[PRAAx] heightCount p (heightAt p j) j ≐ k := by
    refine Prf.eqTrans ?_ cnt
    ipra_congr (heightCount (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, hEq, .eqRefl j]
      using [subst_heightCount]
  exact (congrMul A (Common.congrSg (congrMonus dig cntH))).eqTrans (one_mul _)

/-! ## A smaller digit gives a different removal -/

private theorem admissible_at (p w I : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w)
    (hI : Γ ⊢[PRAAx] lt I (heightBound p)) :
    Γ ⊢[PRAAx] le (exponentDigit p w I) (heightCount p (succ I) (columnCount p)) := by
  have a := adm
  unfold interlacingFormula interlacingSyntax at a
  simp only [formula, BFm.le] at a
  ipra_elim a at I with [hI] using [le, subst_exponentDigit, subst_heightCount]

private theorem separated_of_digit_lt (p w₁ w₂ I : PTm n) (hI : Γ ⊢[PRAAx] lt I (heightBound p))
    (adm : Γ ⊢[PRAAx] interlacingFormula p w₂)
    (hlt : Γ ⊢[PRAAx] lt (exponentDigit p w₁ I) (exponentDigit p w₂ I)) :
    Γ ⊢[PRAAx] removalDiffers p w₁ w₂ ⋏ removalDiffers p w₂ w₁ := by
  let k := exponentDigit p w₁ I
  let j := hitColumn p (succ I) k
  have col := hit_column_spec p (succ I) k (lt_of_lt_of_le hlt (admissible_at p w₂ I adm hI))
  have colour := hit_colour p (succ I) j col.andE₂.andE₁
  have hEq := hit_height p (succ I) j col.andE₂.andE₁
  have r₁ : Γ ⊢[PRAAx] removed p w₁ j ≐ zero :=
    (removed_at_hit p w₁ I j k colour hEq col.andE₂.andE₂).eqTrans
      ((Common.congrSg (monus_self k)).eqTrans sg_zero)
  have positive : Γ ⊢[PRAAx] neg (monus (exponentDigit p w₂ I) k ≐ zero) :=
    .impI (le_lt_absurd _ (Prf.hyp0 : _ ⊢[PRAAx] le (exponentDigit p w₂ I) k) hlt.wk)
  have r₂ : Γ ⊢[PRAAx] removed p w₂ j ≐ one :=
    (removed_at_hit p w₂ I j k colour hEq col.andE₂.andE₂).eqTrans (sg_of_ne positive)
  have ne : Γ ⊢[PRAAx] neg (removed p w₁ j ≐ removed p w₂ j) :=
    .impI (succ_ne_zero' _ (r₂.wk.eqSymm.eqTrans (Prf.hyp0.eqSymm.eqTrans r₁.wk)))
  have ne' : Γ ⊢[PRAAx] neg (removed p w₂ j ≐ removed p w₁ j) :=
    .impI (succ_ne_zero' _ (r₂.wk.eqSymm.eqTrans (Prf.hyp0.eqTrans r₁.wk)))
  exact (removal_differs_intro p w₁ w₂ j col.andE₁ ne).andI (removal_differs_intro p w₂ w₁ j col.andE₁ ne')

/-! ## Two different words differ in a digit -/

private def digitBody : PTm 2 :=
  eqb (exponentDigit (fstT (var 1)) (fstT (sndT (var 1))) (var 0))
    (exponentDigit (fstT (var 1)) (sndT (sndT (var 1))) (var 0))

private theorem digit_body_at (p w w' i : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT p (pairT w w')) ≐ eqb (exponentDigit p w i) (exponentDigit p w' i) := by
  simp only [digitBody, inst2, subst_eqb, subst_exponentDigit, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) p (pairT w w')
  ipra_congr (eqb (exponentDigit (var 0) (var 1) (var 3)) (exponentDigit (var 0) (var 2) (var 3)) : PTm 4)
    with [fst_pair p (pairT w w'), tail.fstE, tail.sndE, .eqRefl i] using [subst_exponentDigit]

private theorem words_equal_of_no_digit (p w w' : PTm n)
    (hw : Γ ⊢[PRAAx] lt w (wordBound p)) (hw' : Γ ⊢[PRAAx] lt w' (wordBound p))
    (none : Γ ⊢[PRAAx] mu digitBody (heightBound p) (pairT p (pairT w w')) ≐ heightBound p) :
    Γ ⊢[PRAAx] w ≐ w' := by
  refine eq_of_digits (exponentRadix p) (heightBound p) w w' (Order.lt_succ_of_le (zero_le _)) hw hw' ?_
  have open_ := (noW_of_eq none).allOpen.wk.impE
    (Prf.hyp0 : lt (var 0) (Syn.shift (heightBound p)) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (var 0) (Syn.shift (heightBound p)))
  rw [shift_pairT, shift_pairT] at open_
  have same : lt (var 0) (Syn.shift (heightBound p)) :: Γ.map Fm.shift ⊢[PRAAx]
      exponentDigit (Syn.shift p) (Syn.shift w) (var 0) ≐ exponentDigit (Syn.shift p) (Syn.shift w') (var 0) := by
    refine .orE (eq_or_ne _ _) Prf.hyp0 ?_
    exact .botE _ (.impE open_.wk ((digit_body_at _ _ _ _).eqTrans (eqb_of_ne Prf.hyp0)))
  simpa only [exponentDigit, Syn.shift, subst_exponentRadix] using same

/-- Two interlacing words at different positions of the enumeration differ in whether they remove
a box from some column. -/
theorem branch_separation_at (p z z' : PTm n) (hz : Γ ⊢[PRAAx] lt z z')
    (hz' : Γ ⊢[PRAAx] lt z' (interlacingCount p)) :
    Γ ⊢[PRAAx] removalDiffers p (entry (interlacingWords p) z) (entry (interlacingWords p) z') := by
  let w := entry (interlacingWords p) z
  let w' := entry (interlacingWords p) z'
  let L := heightBound p
  let I := mu digitBody L (pairT p (pairT w w'))
  have hzc : Γ ⊢[PRAAx] lt z (interlacingCount p) := lt_of_lt_of_le hz (le_of_lt hz')
  have order : Γ ⊢[PRAAx] lt w w' := interlacing_words_increasing p z z' hz hz'
  have bound := retained_word_bound p z hzc
  have bound' := retained_word_bound p z' hz'
  have adm := retained_interlacing p z hzc
  have adm' := retained_interlacing p z' hz'
  refine .orE (lt_or_eq_of_le (mu_le (f := digitBody) L (pairT p (pairT w w')))) ?_ ?_
  · have off : (lt I L) :: Γ ⊢[PRAAx] eqb (exponentDigit p w I) (exponentDigit p w' I) ≐ zero :=
      (digit_body_at p w w' I).eqSymm.eqTrans (accepted_of_lt Prf.hyp0)
    have ne : (lt I L) :: Γ ⊢[PRAAx] neg (exponentDigit p w I ≐ exponentDigit p w' I) :=
      .impI (succ_ne_zero' _ ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans off.wk))
    refine .orE (lt_or_le (exponentDigit p w I) (exponentDigit p w' I)) ?_ ?_
    · exact (separated_of_digit_lt p w w' I Prf.hyp1 adm'.wk.wk Prf.hyp0).andE₁
    · refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le (exponentDigit p w' I) (exponentDigit p w I)) :: (lt I L) :: Γ
          ⊢[PRAAx] le (exponentDigit p w' I) (exponentDigit p w I))) ?_ ?_
      · exact (separated_of_digit_lt p w' w I Prf.hyp1.wk adm.wk.wk.wk Prf.hyp0).andE₂
      · exact .botE _ (.impE ne.wk.wk Prf.hyp0.eqSymm)
  · have same := words_equal_of_no_digit p w w' bound.wk bound'.wk Prf.hyp0
    exact lt_irrefl _ _ (lt_congr same (.eqRefl _) order.wk)

/-- Different branches of a profile remove the eliminated row from different columns: the closed
separation statement, with the profile and the two branch ordinals as free variables. -/
theorem branch_separation : ([] : List (Fm PTm 3)) ⊢[PRAAx] branchSeparationFormula :=
  .impI (.impI (branch_separation_at (var 0) (var 1) (var 2) Prf.hyp1 Prf.hyp0))

/-- The computed source family has no repeated word: for an arbitrary packed shape and row count,
in every cell of the table two members at different positions differ at a live slot. -/
theorem family_no_repeats (S q : PTm n) : Γ ⊢[PRAAx] familyDistinct S q :=
  family_distinct branch_separation S q

/-- The same statement at two positions of one cell. -/
theorem family_members_distinct (S q c t t' : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S))
    (ht' : Γ ⊢[PRAAx] lt t' (length (familyAt S q c))) (htt : Γ ⊢[PRAAx] lt t t') :
    Γ ⊢[PRAAx] wordsDiffer S c (entry (familyAt S q c) t) (entry (familyAt S q c) t') :=
  family_members_differ branch_separation S q c t t' hc ht' htt

/-- The statement closed over its inputs: one derivation with the packed shape and the row count
universally quantified in the object language. -/
theorem family_no_repeats_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2 (familyDistinct (var 0) (var 1)) :=
  closeUniv 2 (family_no_repeats _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSeparation
