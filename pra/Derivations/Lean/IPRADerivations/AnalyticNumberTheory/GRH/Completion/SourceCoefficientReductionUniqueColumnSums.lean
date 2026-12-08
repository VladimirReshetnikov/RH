import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotMember
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotBranchOrder
import IPRADerivations.Core.OrderTactics

/-!
# Sums over the columns that an interlacing word shortens

For a profile `p` and a word `w`, `removed p w j` is the bit that the word shortens the column `j`, and
`shorterHeight p w j` is the new height. `SourceCoefficientReductionPivotBranchOrder` evaluates the sum of
`removed p w j * R ^ shorterHeight p w j`. This module does the same for an arbitrary function of the new height.

* `removed_sum`: for every program `G : PTm 2` and datum `y`, if `w` is below `wordBound p` and satisfies the
  interlacing constraints, then

      Σ_{j < columnCount p} removed p w j · G(shorterHeight p w j, y) = Σ_{I < heightBound p} digit_I(w) · G(I, y).

For the cells of the family table of a packed shape `S` let

    tableWeight S c τ k = Σ_{j < columns S} eqb (columnColours S)[j] τ · sg (tableRowHeight S c j - k)

be the number of columns of the colour `τ` whose height in the cell `c` exceeds `k`. Proved, for arbitrary terms
in an arbitrary context:

* `table_weight_count`: `tableWeight S c τ k = heightCount (profile S r c) (k + 1) N + tableWeight S c τ (k + 1)`
  for `τ = (rowColours S)[r]` and `N` the column count;
* `table_weight_child`: for an interlacing word `w` of the profile of the cell `c` at the row `r`, and `k` below the
  height bound, `tableWeight S c τ k` is the weight of the child cell plus `digit_k(w)` if `τ = (rowColours S)[r]`, and
  is the weight of the child cell otherwise;
* `table_weight_high`: the weight is zero for `k` from the height bound on;
* `zero_cell`: a cell of the table all of whose weights for the colours of the columns are zero at `k = 0` is the
  cell zero.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueColumnSums

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionDiffer (removed_zero_or_one)
open SourceCoefficientReductionPivotBranchOrder (digitsCapped digits_capped_of_interlacing digits_capped_at)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightBound subst_heightBound heightAt subst_heightAt colourAt subst_colourAt
    activeColour subst_activeColour exponentDigit subst_exponentDigit heightHit subst_heightHit heightCount
    subst_heightCount height_count_zero height_count_succ removed subst_removed removed_le_one shorterHeight
    subst_shorterHeight shorter_height_balance input_column_count input_height_at input_colour_at
    input_active_colour input_height_bound)
open TerminalInterlacingWords (interlacingFormula wordBound subst_wordBound)
open TerminalSourceFamilyRowBounds (tableRowHeight subst_tableRowHeight table_child_height)
open TerminalSourceFamilyTable
  (tableSize profile subst_profile columns subst_columns columnColours subst_columnColours rowColours
    subst_rowColours childAddress subst_childAddress)
open TerminalSourceHeightWords
  (decodedHeights heightWord subst_heightWord height_pack_decode decoded_heights_bounded bounded_height_at)

open private cap_of_le cap_step height_hit_le_one removed_at_height digit_beyond from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotBranchOrder

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Sums over the shortened columns -/

section General

variable (G : PTm 2)

/-- The capped digit at the position `I` times `G(I, y)`. -/
def capped (p w J y I : PTm n) : PTm n :=
  monus (exponentDigit p w I) (monus (exponentDigit p w I) (heightCount p (succ I) J)) * inst2 G I y

/-- The change of `capped` when the column `J` is added. -/
def increment (p w J y I : PTm n) : PTm n :=
  (heightHit p (succ I) J * sg (monus (exponentDigit p w I) (heightCount p (succ I) J))) * inst2 G I y

/-- The contribution of the column `j`. -/
def shortened (p w y j : PTm n) : PTm n := removed p w j * inst2 G (shorterHeight p w j) y

ipra_subst capped [subst_exponentDigit, subst_heightCount, subst_inst2, PTm.subst_mul, PTm.subst_monus,
  ConciseIPRA.PTm.subst_succ]
ipra_subst increment [subst_exponentDigit, subst_heightCount, subst_heightHit, subst_inst2, PTm.subst_mul,
  PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
ipra_subst shortened [subst_removed, subst_shorterHeight, subst_inst2, PTm.subst_mul]

private def cappedBody : PTm 2 :=
  capped G (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

private def incrementBody : PTm 2 :=
  increment G (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

/-- The summand program of `shortenedSum`. -/
def shortenedBody : PTm 2 := shortened G (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The sum of the contributions of the first `J` columns. -/
def shortenedSum (p w y J : PTm n) : PTm n := ap2 (sumF (shortenedBody G)) J (pairT p (pairT w y))

private def data (p w J y : PTm n) : PTm n := pairT p (pairT w (pairT J y))

private def cappedSum (p w y J : PTm n) : PTm n := ap2 (sumF (cappedBody G)) (heightBound p) (data p w J y)

private def incrementSum (p w y J : PTm n) : PTm n := ap2 (sumF (incrementBody G)) (heightBound p) (data p w J y)

ipra_subst shortenedSum [subst_ap2, subst_pairT]
ipra_subst data [subst_pairT]
ipra_subst cappedSum [subst_ap2, subst_heightBound, subst_data]
ipra_subst incrementSum [subst_ap2, subst_heightBound, subst_data]

private theorem capped_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (cappedBody G) I (data p w J y) ≐ capped G p w J y I := by
  have read : inst2 (cappedBody G) I (data p w J y) =
      capped G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
        (sndT (sndT (sndT (data p w J y)))) I := by
    rw [cappedBody, inst2, subst_capped]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
  have t2 := t1.sndE
  unfold data
  ipra_congr (capped G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_capped]

private theorem increment_at (p w J y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (incrementBody G) I (data p w J y) ≐ increment G p w J y I := by
  have read : inst2 (incrementBody G) I (data p w J y) =
      increment G (fstT (data p w J y)) (fstT (sndT (data p w J y))) (fstT (sndT (sndT (data p w J y))))
        (sndT (sndT (sndT (data p w J y)))) I := by
    rw [incrementBody, inst2, subst_increment]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w (pairT J y))
  have t2 := t1.sndE
  unfold data
  ipra_congr (increment G (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair p (pairT w (pairT J y)), t1.fstE, t2.fstE, t2.sndE, .eqRefl I] using [subst_increment]

theorem shortened_at (p w y j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shortenedBody G) j (pairT p (pairT w y)) ≐ shortened G p w y j := by
  have read : inst2 (shortenedBody G) j (pairT p (pairT w y)) =
      shortened G (fstT (pairT p (pairT w y))) (fstT (sndT (pairT p (pairT w y)))) (sndT (sndT (pairT p (pairT w y))))
        j := by
    rw [shortenedBody, inst2, subst_shortened]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w y)
  ipra_congr (shortened G (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w y), t1.fstE, t1.sndE, .eqRefl j] using [subst_shortened]

private theorem capped_succ (p w J y I : PTm n) :
    Γ ⊢[PRAAx] capped G p w (succ J) y I ≐ capped G p w J y I + increment G p w J y I := by
  have step := cap_step (Γ := Γ) (exponentDigit p w I) (heightCount p (succ I) J) (heightHit p (succ I) J)
    (height_hit_le_one p (succ I) J)
  have lhs := (congrMonus (.eqRefl (exponentDigit p w I))
    (congrMonus (.eqRefl (exponentDigit p w I)) (height_count_succ (Γ := Γ) p (succ I) J))).eqTrans step
  exact (congrMul lhs (.eqRefl _)).eqTrans (add_mul _ _ _)

private theorem capped_zero (p w y I : PTm n) : Γ ⊢[PRAAx] capped G p w zero y I ≐ zero :=
  mul_eq_zero_of_left ((congrMonus (.eqRefl _)
    ((congrMonus (.eqRefl _) (height_count_zero p (succ I))).eqTrans (monus_zero _))).eqTrans (monus_self _))

private theorem increment_zero_height (p w J y I : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] increment G p w J y I ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right
    (eqb_of_ne (.impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans hz.wk))))))

private theorem increment_off (p w J y I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀)
    (ne : Γ ⊢[PRAAx] neg (I₀ ≐ I)) : Γ ⊢[PRAAx] increment G p w J y I ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right
    (eqb_of_ne (.impI (.impE ne.wk (succ_inj (hh.wk.eqSymm.eqTrans Prf.hyp0)))))))

private theorem increment_on (p w J y I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] increment G p w J y I₀ ≐ removed p w J * inst2 G I₀ y := by
  have hit : Γ ⊢[PRAAx] heightHit p (succ I₀) J ≐ eqb (colourAt p J) (activeColour p) :=
    (congrMul (.eqRefl _) (eqb_of_eq hh)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  exact congrMul ((congrMul hit (.eqRefl _)).eqTrans (removed_at_height p w J I₀ hh).eqSymm) (.eqRefl _)

private theorem shortened_at_height (p w J y I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] shortened G p w y J ≐ removed p w J * inst2 G I₀ y := by
  refine .orE (removed_zero_or_one p w J) ?_ ?_
  · exact (mul_eq_zero_of_left Prf.hyp0).eqTrans (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · have short : (removed p w J ≐ one) :: Γ ⊢[PRAAx] shorterHeight p w J ≐ I₀ :=
      (congrMonus hh.wk Prf.hyp0).eqTrans ((succ_monus_succ I₀ zero).eqTrans (monus_zero I₀))
    exact congrMul (.eqRefl _) (congrInst2 G short (.eqRefl _))

private theorem increment_delta (p w J y I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] inst2 (incrementBody G) I (data p w J y) ≐
      inst2 (dB (incrementBody G)) I (pairT I₀ (data p w J y)) := by
  rw [inst2_dB]
  have right : Γ ⊢[PRAAx] eqb (fstT (pairT I₀ (data p w J y))) I *
      inst2 (incrementBody G) I (sndT (pairT I₀ (data p w J y))) ≐ eqb I₀ I * increment G p w J y I :=
    congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl I))
      ((congrInst2 (incrementBody G) (.eqRefl I) (snd_pair _ _)).eqTrans (increment_at G p w J y I))
  refine (increment_at G p w J y I).eqTrans (Prf.eqTrans ?_ right.eqSymm)
  refine .orE (eq_or_ne I₀ I) ?_ ?_
  · exact ((congrMul (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (increment_off G p w J y I₀ I hh.wk Prf.hyp0).eqTrans
      (mul_eq_zero_of_right (increment_off G p w J y I₀ I hh.wk Prf.hyp0)).eqSymm

private theorem increment_sum_zero_height (p w J y : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] incrementSum G p w y J ≐ shortened G p w y J := by
  have sumZero : Γ ⊢[PRAAx] incrementSum G p w y J ≐ zero := by
    unfold incrementSum
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hI] with [hz] using [subst_data, subst_heightAt, subst_heightBound]
    exact (increment_at G _ _ _ _ (var 0)).eqTrans (increment_zero_height G _ _ _ _ _ hz)
  have gone : Γ ⊢[PRAAx] removed p w J ≐ zero := by
    unfold removed
    exact mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg hz).eqTrans sg_zero))
  exact sumZero.eqTrans (mul_eq_zero_of_left gone).eqSymm

private theorem increment_sum_at_height (p w J y I₀ : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) : Γ ⊢[PRAAx] incrementSum G p w y J ≐ shortened G p w y J := by
  refine Prf.eqTrans ?_ (shortened_at_height G p w J y I₀ hh).eqSymm
  refine .orE (lt_or_le I₀ (heightBound p)) ?_ ?_
  · have hh' : (lt I₀ (heightBound p)) :: Γ ⊢[PRAAx] heightAt p J ≐ succ I₀ := hh.wk
    have spread : (lt I₀ (heightBound p)) :: Γ ⊢[PRAAx] incrementSum G p w y J ≐
        ap2 (sumF (dB (incrementBody G))) (heightBound p) (pairT I₀ (data p w J y)) := by
      unfold incrementSum
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [hI] with [hh'] using [subst_data, subst_pairT, subst_heightAt, subst_heightBound]
      exact increment_delta G _ _ _ _ _ (var 0) hh'
    exact spread.eqTrans ((sum_delta (incrementBody G) Prf.hyp0).eqTrans
      ((increment_at G p w J y I₀).eqTrans (increment_on G p w J y I₀ hh')))
  · have hh' : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] heightAt p J ≐ succ I₀ := hh.wk
    have beyond : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] le (heightBound p) I₀ := Prf.hyp0
    have sumZero : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] incrementSum G p w y J ≐ zero := by
      unfold incrementSum
      refine sum_zero_of_bounded _ _ _ ?_
      ipra_enter [hI] with [hh', beyond] using [subst_data, subst_heightAt, subst_heightBound]
      exact (increment_at G _ _ _ _ (var 0)).eqTrans (increment_off G _ _ _ _ _ (var 0) hh'
        (.impI (lt_irrefl _ _ (lt_of_lt_of_le (lt_congr Prf.hyp0.eqSymm (.eqRefl _) hI.wk) beyond.wk))))
    have noDigit := digit_beyond p w I₀ bound.wk beyond
    have gone : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] removed p w J ≐ zero :=
      (removed_at_height p w J I₀ hh').eqTrans (mul_eq_zero_of_right
        ((Common.congrSg ((congrMonus noDigit (.eqRefl _)).eqTrans (zero_monus _))).eqTrans sg_zero))
    exact sumZero.eqTrans (mul_eq_zero_of_left gone).eqSymm

private theorem increment_sum (p w J y : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] incrementSum G p w y J ≐ shortened G p w y J :=
  .orE (zero_or_succ (heightAt p J)) (increment_sum_zero_height G p w J y Prf.hyp0)
    (increment_sum_at_height G p w J y (pred (heightAt p J)) bound.wk Prf.hyp0)

private theorem capped_sum_succ (p w J y : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] cappedSum G p w y (succ J) ≐ cappedSum G p w y J + shortened G p w y J := by
  have pointwise : Γ ⊢[PRAAx] cappedSum G p w y (succ J) ≐
      ap2 (sumF (addBody (cappedBody G) (incrementBody G))) (heightBound p) (data p w J y) := by
    unfold cappedSum
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hI] using [subst_data, subst_heightBound, ConciseIPRA.PTm.subst_succ]
    rw [inst2_addBody]
    exact (capped_at G _ _ _ _ (var 0)).eqTrans ((capped_succ G _ _ _ _ (var 0)).eqTrans
      (congrAdd (capped_at G _ _ _ _ (var 0)).eqSymm (increment_at G _ _ _ _ (var 0)).eqSymm))
  exact pointwise.eqTrans ((sum_add _ _ _ _).eqTrans (congrAdd (.eqRefl _) (increment_sum G p w J y bound)))

private theorem capped_sum_zero (p w y : PTm n) : Γ ⊢[PRAAx] cappedSum G p w y zero ≐ zero := by
  unfold cappedSum
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hI] using [subst_data, subst_heightBound, ConciseIPRA.PTm.subst_zero]
  exact (capped_at G _ _ _ _ (var 0)).eqTrans (capped_zero G _ _ _ (var 0))

private theorem shortened_prefix (p w y J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] shortenedSum G p w y J ≐ cappedSum G p w y J := by
  ipra_qfind_at J with (shortenedSum G (Syn.shift p) (Syn.shift w) (Syn.shift y) (var 0) ≐
    cappedSum G (Syn.shift p) (Syn.shift w) (Syn.shift y) (var 0)) [subst_shortenedSum, subst_cappedSum]
  · exact (sum_zero _ _).eqTrans (capped_sum_zero G p w y).eqSymm
  · ipra_step [ih] with [bound] using [subst_wordBound, subst_shortenedSum, subst_cappedSum]
    exact ((sum_succ' (shortenedBody G) _ _).eqTrans (congrAdd (.eqRefl _) (shortened_at G _ _ _ _))).eqTrans
      ((congrAdd ih (.eqRefl _)).eqTrans (capped_sum_succ G _ _ _ _ bound).eqSymm)

/-- The summand of `digitSum`: the digit of `w` at the position `I` times `G(I, y)`. -/
def digitProduct (p w y I : PTm n) : PTm n := exponentDigit p w I * inst2 G I y

ipra_subst digitProduct [subst_exponentDigit, subst_inst2, PTm.subst_mul]

/-- The summand program of `digitSum`. -/
def digitProductBody : PTm 2 := digitProduct G (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The sum of the digits of `w` at the positions below the height bound, weighted by `G`. -/
def digitSum (p w y : PTm n) : PTm n := ap2 (sumF (digitProductBody G)) (heightBound p) (pairT p (pairT w y))

ipra_subst digitSum [subst_ap2, subst_heightBound, subst_pairT]

theorem digit_product_at (p w y I : PTm n) :
    Γ ⊢[PRAAx] inst2 (digitProductBody G) I (pairT p (pairT w y)) ≐ digitProduct G p w y I := by
  have read : inst2 (digitProductBody G) I (pairT p (pairT w y)) =
      digitProduct G (fstT (pairT p (pairT w y))) (fstT (sndT (pairT p (pairT w y))))
        (sndT (sndT (pairT p (pairT w y)))) I := by
    rw [digitProductBody, inst2, subst_digitProduct]
    simp only [subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [read]
  have t1 := snd_pair (Γ := Γ) p (pairT w y)
  ipra_congr (digitProduct G (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w y), t1.fstE, t1.sndE, .eqRefl I] using [subst_digitProduct]

private theorem capped_full (p w y I : PTm n)
    (h : Γ ⊢[PRAAx] le (exponentDigit p w I) (heightCount p (succ I) (columnCount p))) :
    Γ ⊢[PRAAx] capped G p w (columnCount p) y I ≐ digitProduct G p w y I :=
  congrMul (cap_of_le _ _ h) (.eqRefl _)

/-- The sum of `G` over the new heights of the columns that an interlacing word shortens is the sum of `G` over the
positions, weighted by the digits of the word. -/
theorem removed_sum (p w y : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] shortenedSum G p w y (columnCount p) ≐ digitSum G p w y := by
  refine (shortened_prefix G p w y (columnCount p) bound).eqTrans ?_
  have limits := digits_capped_of_interlacing p w adm
  unfold cappedSum digitSum
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hI] with [limits] using [SourceCoefficientReductionPivotBranchOrder.subst_digitsCapped, subst_data,
    subst_pairT, subst_heightBound, subst_columnCount]
  exact (capped_at G _ _ _ _ (var 0)).eqTrans
    ((capped_full G _ _ _ _ (digits_capped_at _ _ (var 0) limits hI)).eqTrans (digit_product_at G _ _ _ (var 0)).eqSymm)

end General

/-! ## The weight of a cell of the table -/

/-- The summand of the column `j`. -/
def weightTerm (S c τ k j : PTm n) : PTm n :=
  eqb (entry (columnColours S) j) τ * sg (monus (tableRowHeight S c j) k)

ipra_subst weightTerm [PTm.subst_mul, subst_eqb, subst_entry, subst_columnColours, PTm.subst_monus,
  subst_tableRowHeight, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The data of the weight. -/
def weightData (S c τ k : PTm n) : PTm n := pairT S (pairT c (pairT τ k))

ipra_subst weightData [subst_pairT]

/-- The summand program of the weight. -/
def weightBody : PTm 2 :=
  weightTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1)))) (var 0)

theorem weight_body_at (S c τ k j : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody j (weightData S c τ k) ≐ weightTerm S c τ k j := by
  simp only [weightBody, weightData, inst2, subst_weightTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) S (pairT c (pairT τ k))
  have t2 := t1.sndE
  ipra_congr (weightTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair S (pairT c (pairT τ k)), t1.fstE, t2.fstE, t2.sndE, .eqRefl j] using [subst_weightTerm]

/-- The number of columns of the colour `τ` whose height in the cell `c` exceeds `k`. -/
def tableWeight (S c τ k : PTm n) : PTm n := ap2 (sumF weightBody) (columns S) (weightData S c τ k)

ipra_subst tableWeight [subst_ap2, subst_columns, subst_weightData]

/-- `sg (h - k) = [h = k + 1] + sg (h - (k + 1))`. -/
theorem height_step (h k : PTm n) :
    Γ ⊢[PRAAx] sg (monus h k) ≐ eqb h (succ k) + sg (monus h (succ k)) := by
  refine .orE (lt_or_le k h) ?_ ?_
  · have hk : lt k h :: Γ ⊢[PRAAx] lt k h := Prf.hyp0
    have left := Common.sg_of_one_le (Common.one_le_monus_of_lt k h hk)
    refine left.eqTrans (Prf.eqSymm ?_)
    refine .orE (lt_or_eq_of_le (hk : lt k h :: Γ ⊢[PRAAx] le (succ k) h)) ?_ ?_
    · exact (congrAdd (eqb_of_ne (Order.ne_symm (Common.ne_of_lt Prf.hyp0)))
        (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ Prf.hyp0))).eqTrans (zero_add one)
    · exact (congrAdd (eqb_of_eq Prf.hyp0.eqSymm)
        ((Common.congrSg (monus_eq_zero_of_eq Prf.hyp0)).eqTrans sg_zero)).eqTrans (add_zero one)
  · have hk : le h k :: Γ ⊢[PRAAx] le h k := Prf.hyp0
    exact ((Common.congrSg hk).eqTrans sg_zero).eqTrans
      ((congrAdd (eqb_of_ne (Common.ne_of_lt (Order.lt_succ_of_le hk)))
        ((Common.congrSg (le_trans hk (le_succ_self k))).eqTrans sg_zero)).eqTrans (add_zero zero)).eqSymm

/-- `sg ((h + 1) - k) = sg (h - k) + [h = k]`. -/
theorem restored_step (h k : PTm n) :
    Γ ⊢[PRAAx] sg (monus (succ h) k) ≐ sg (monus h k) + eqb h k := by
  refine .orE (lt_or_le h k) ?_ ?_
  · have hk : lt h k :: Γ ⊢[PRAAx] lt h k := Prf.hyp0
    exact ((Common.congrSg (hk : lt h k :: Γ ⊢[PRAAx] monus (succ h) k ≐ zero)).eqTrans sg_zero).eqTrans
      ((congrAdd ((Common.congrSg (le_of_lt hk)).eqTrans sg_zero) (eqb_of_ne (Common.ne_of_lt hk))).eqTrans
        (add_zero zero)).eqSymm
  · have hk : le k h :: Γ ⊢[PRAAx] le k h := Prf.hyp0
    refine (Common.sg_of_one_le (Common.one_le_monus_of_lt k (succ h) (Order.lt_succ_of_le hk))).eqTrans
      (Prf.eqSymm ?_)
    refine .orE (lt_or_eq_of_le hk) ?_ ?_
    · exact (congrAdd (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ Prf.hyp0))
        (eqb_of_ne (Order.ne_symm (Common.ne_of_lt Prf.hyp0)))).eqTrans (add_zero one)
    · exact (congrAdd ((Common.congrSg (monus_eq_zero_of_eq Prf.hyp0)).eqTrans sg_zero)
        (eqb_of_eq Prf.hyp0.eqSymm)).eqTrans (zero_add one)

/-! ## The weight and the number of columns of one height -/

section Cell

variable (S r c w τ k : PTm n)

private theorem count_term (j : PTm n) :
    Γ ⊢[PRAAx] weightTerm S c (entry (rowColours S) r) k j ≐
      heightHit (profile S r c) (succ k) j + weightTerm S c (entry (rowColours S) r) (succ k) j := by
  have hit : Γ ⊢[PRAAx] heightHit (profile S r c) (succ k) j ≐
      eqb (entry (columnColours S) j) (entry (rowColours S) r) * eqb (tableRowHeight S c j) (succ k) :=
    congrMul (Common.congrEqb (input_colour_at _ _ _ _ _ _) (input_active_colour _ _ _ _ _))
      (Common.congrEqb (input_height_at _ _ _ _ _ _) (.eqRefl _))
  exact (congrMul (.eqRefl _) (height_step _ k)).eqTrans ((mul_add _ _ _).eqTrans (congrAdd hit.eqSymm (.eqRefl _)))

private theorem count_next (J : PTm n)
    (ih : Γ ⊢[PRAAx] ap2 (sumF weightBody) J (weightData S c (entry (rowColours S) r) k) ≐
      heightCount (profile S r c) (succ k) J +
        ap2 (sumF weightBody) J (weightData S c (entry (rowColours S) r) (succ k))) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) (succ J) (weightData S c (entry (rowColours S) r) k) ≐
      heightCount (profile S r c) (succ k) (succ J) +
        ap2 (sumF weightBody) (succ J) (weightData S c (entry (rowColours S) r) (succ k)) := by
  have s1 := (sum_succ' (Γ := Γ) weightBody J (weightData S c (entry (rowColours S) r) k)).eqTrans
    (congrAdd (.eqRefl _) (weight_body_at _ _ _ _ J))
  have s2 := (sum_succ' (Γ := Γ) weightBody J (weightData S c (entry (rowColours S) r) (succ k))).eqTrans
    (congrAdd (.eqRefl _) (weight_body_at _ _ _ _ J))
  have s3 := height_count_succ (Γ := Γ) (profile S r c) (succ k) J
  have term := count_term (Γ := Γ) S r c k J
  ipra_lc natEq s1 - natEq s2 - natEq s3 + natEq term + natEq ih

private theorem count_prefix (J : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) J (weightData S c (entry (rowColours S) r) k) ≐
      heightCount (profile S r c) (succ k) J +
        ap2 (sumF weightBody) J (weightData S c (entry (rowColours S) r) (succ k)) := by
  ipra_qfind_at J with (ap2 (sumF weightBody) (var 0)
      (weightData (Syn.shift S) (Syn.shift c) (entry (rowColours (Syn.shift S)) (Syn.shift r)) (Syn.shift k)) ≐
      heightCount (profile (Syn.shift S) (Syn.shift r) (Syn.shift c)) (succ (Syn.shift k)) (var 0) +
        ap2 (sumF weightBody) (var 0)
          (weightData (Syn.shift S) (Syn.shift c) (entry (rowColours (Syn.shift S)) (Syn.shift r))
            (succ (Syn.shift k))))
    [subst_ap2, subst_weightData, subst_heightCount, subst_profile, subst_entry, subst_rowColours]
  · exact (sum_zero _ _).eqTrans ((congrAdd (height_count_zero _ _) (sum_zero _ _)).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih] using [subst_ap2, subst_weightData, subst_heightCount, subst_profile, subst_entry,
      subst_rowColours, ConciseIPRA.PTm.subst_succ]
    exact count_next _ _ _ _ (var 0) ih

/-- The weight of the colour of the row `r` at `k` is the number of columns of that colour and the height `k + 1`
plus the weight at `k + 1`. -/
theorem table_weight_count :
    Γ ⊢[PRAAx] tableWeight S c (entry (rowColours S) r) k ≐
      heightCount (profile S r c) (succ k) (columnCount (profile S r c)) +
        tableWeight S c (entry (rowColours S) r) (succ k) := by
  have columnsEq : Γ ⊢[PRAAx] columns S ≐ columnCount (profile S r c) := (input_column_count _ _ _ _ _).eqSymm
  refine (count_prefix S r c k (columns S)).eqTrans (congrAdd ?_ (.eqRefl _))
  ipra_congr (heightCount (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (profile S r c), .eqRefl (succ k), columnsEq]
    using [subst_heightCount]

/-! ## The weight of the child cell -/

/-- The function `I ↦ [I = k]`. -/
def equalBody : PTm 2 := eqb (var 0) (var 1)

theorem equal_body_at (I y : PTm n) : inst2 equalBody I y = eqb I y := by
  simp only [equalBody, inst2, subst_eqb, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem child_term (j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] weightTerm S c τ k j ≐
      weightTerm S (childAddress (profile S r c) w) τ k j +
        eqb (entry (rowColours S) r) τ * shortened equalBody (profile S r c) w k j := by
  let p := profile S r c
  have balance := shorter_height_balance (Γ := Γ) p w j
  have height : Γ ⊢[PRAAx] heightAt p j ≐ tableRowHeight S c j := input_height_at _ _ _ _ _ _
  have child : Γ ⊢[PRAAx] tableRowHeight S (childAddress p w) j ≐ shorterHeight p w j :=
    table_child_height S r c w j hj
  have childTerm : Γ ⊢[PRAAx] weightTerm S (childAddress p w) τ k j ≐
      eqb (entry (columnColours S) j) τ * sg (monus (shorterHeight p w j) k) :=
    congrMul (.eqRefl _) (Common.congrSg (congrMonus child (.eqRefl k)))
  refine .orE (removed_zero_or_one p w j) ?_ ?_
  · have bit : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] removed p w j ≐ zero := Prf.hyp0
    have same : (removed p w j ≐ zero) :: Γ ⊢[PRAAx] tableRowHeight S c j ≐ shorterHeight p w j :=
      height.wk.eqSymm.eqTrans (balance.wk.eqSymm.eqTrans ((congrAdd (.eqRefl _) bit).eqTrans (add_zero _)))
    exact (congrMul (.eqRefl _) (Common.congrSg (congrMonus same (.eqRefl k)))).eqTrans
      (childTerm.wk.eqSymm.eqTrans ((add_zero _).eqSymm.eqTrans
        (congrAdd (.eqRefl _) (mul_eq_zero_of_right (mul_eq_zero_of_left bit)).eqSymm)))
  · have bit : (removed p w j ≐ one) :: Γ ⊢[PRAAx] removed p w j ≐ one := Prf.hyp0
    have same : (removed p w j ≐ one) :: Γ ⊢[PRAAx] tableRowHeight S c j ≐ succ (shorterHeight p w j) :=
      height.wk.eqSymm.eqTrans (balance.wk.eqSymm.eqTrans
        ((congrAdd (.eqRefl _) bit).eqTrans (succ_eq_add_one _).eqSymm))
    have colour : (removed p w j ≐ one) :: Γ ⊢[PRAAx]
        entry (columnColours S) j ≐ entry (rowColours S) r := by
      refine .orE (eq_or_ne (colourAt p j) (activeColour p)) ?_ ?_
      · exact (input_colour_at _ _ _ _ _ _).eqSymm.eqTrans (Prf.hyp0.eqTrans (input_active_colour _ _ _ _ _))
      · have off : neg (colourAt p j ≐ activeColour p) :: (removed p w j ≐ one) :: Γ ⊢[PRAAx]
            removed p w j ≐ zero := by
          unfold removed
          exact mul_eq_zero_of_left (mul_eq_zero_of_right (eqb_of_ne Prf.hyp0))
        exact succ_ne_zero' _ (bit.wk.eqSymm.eqTrans off)
    have colourBit : (removed p w j ≐ one) :: Γ ⊢[PRAAx]
        eqb (entry (columnColours S) j) τ ≐ eqb (entry (rowColours S) r) τ := Common.congrEqb colour (.eqRefl τ)
    have atom : (removed p w j ≐ one) :: Γ ⊢[PRAAx]
        shortened equalBody p w k j ≐ eqb (shorterHeight p w j) k := by
      unfold shortened
      rw [equal_body_at]
      exact (congrMul bit (.eqRefl _)).eqTrans (one_mul _)
    exact (congrMul (.eqRefl _) ((Common.congrSg (congrMonus same (.eqRefl k))).eqTrans (restored_step _ k))).eqTrans
      ((mul_add _ _ _).eqTrans (congrAdd childTerm.wk.eqSymm (congrMul colourBit atom.eqSymm)))

private theorem child_next (J : PTm n) (hJ : Γ ⊢[PRAAx] lt J (columns S))
    (ih : Γ ⊢[PRAAx] ap2 (sumF weightBody) J (weightData S c τ k) ≐
      ap2 (sumF weightBody) J (weightData S (childAddress (profile S r c) w) τ k) +
        eqb (entry (rowColours S) r) τ * shortenedSum equalBody (profile S r c) w k J) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) (succ J) (weightData S c τ k) ≐
      ap2 (sumF weightBody) (succ J) (weightData S (childAddress (profile S r c) w) τ k) +
        eqb (entry (rowColours S) r) τ * shortenedSum equalBody (profile S r c) w k (succ J) := by
  have s1 := (sum_succ' (Γ := Γ) weightBody J (weightData S c τ k)).eqTrans
    (congrAdd (.eqRefl _) (weight_body_at _ _ _ _ J))
  have s2 := (sum_succ' (Γ := Γ) weightBody J (weightData S (childAddress (profile S r c) w) τ k)).eqTrans
    (congrAdd (.eqRefl _) (weight_body_at _ _ _ _ J))
  have s3 : Γ ⊢[PRAAx] shortenedSum equalBody (profile S r c) w k (succ J) ≐
      shortenedSum equalBody (profile S r c) w k J + shortened equalBody (profile S r c) w k J :=
    (sum_succ' (shortenedBody equalBody) J _).eqTrans (congrAdd (.eqRefl _) (shortened_at equalBody _ _ _ J))
  have s4 := congrMul (Prf.eqRefl (Ax := PRAAx) (Γ := Γ) (eqb (entry (rowColours S) r) τ)) s3
  have term := child_term S r c w τ k J hJ
  ipra_lc natEq s1 - natEq s2 - natEq s4 + natEq term + natEq ih

private theorem child_prefix (J : PTm n) (hJ : Γ ⊢[PRAAx] le J (columns S)) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) J (weightData S c τ k) ≐
      ap2 (sumF weightBody) J (weightData S (childAddress (profile S r c) w) τ k) +
        eqb (entry (rowColours S) r) τ * shortenedSum equalBody (profile S r c) w k J := by
  ipra_qfind_upto J with (ap2 (sumF weightBody) (var 0)
      (weightData (Syn.shift S) (Syn.shift c) (Syn.shift τ) (Syn.shift k)) ≐
      ap2 (sumF weightBody) (var 0)
          (weightData (Syn.shift S)
            (childAddress (profile (Syn.shift S) (Syn.shift r) (Syn.shift c)) (Syn.shift w)) (Syn.shift τ)
            (Syn.shift k)) +
        eqb (entry (rowColours (Syn.shift S)) (Syn.shift r)) (Syn.shift τ) *
          shortenedSum equalBody (profile (Syn.shift S) (Syn.shift r) (Syn.shift c)) (Syn.shift w) (Syn.shift k)
            (var 0))
    (trivial) [subst_ap2, subst_weightData, subst_childAddress, subst_profile, subst_eqb, subst_entry,
      subst_rowColours, subst_shortenedSum]
  · exact (sum_zero _ _).eqTrans ((congrAdd (sum_zero _ _) ((congrMul (.eqRefl _) (sum_zero _ _)).eqTrans
      (mul_zero _))).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih, hlt] with [hJ] using [subst_ap2, subst_weightData, subst_childAddress, subst_profile, subst_eqb,
      subst_entry, subst_rowColours, subst_shortenedSum, subst_columns, subst_le, ConciseIPRA.PTm.subst_succ]
    exact child_next _ _ _ _ _ _ (var 0) (lt_of_lt_of_le hlt hJ) ih

private theorem select_digit (hk : Γ ⊢[PRAAx] lt k (heightBound (profile S r c))) :
    Γ ⊢[PRAAx] digitSum equalBody (profile S r c) w k ≐ exponentDigit (profile S r c) w k := by
  let p := profile S r c
  let G : PTm 2 := exponentDigit (fstT (var 1)) (sndT (var 1)) (var 0)
  have value (I : PTm n) : Γ ⊢[PRAAx] inst2 G I (pairT p w) ≐ exponentDigit p w I := by
    simp only [G, inst2, subst_exponentDigit, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ipra_congr (exponentDigit (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p w, snd_pair p w, .eqRefl I]
      using [subst_exponentDigit]
  have spread : Γ ⊢[PRAAx] digitSum equalBody p w k ≐ ap2 (sumF (dB G)) (heightBound p) (pairT k (pairT p w)) := by
    unfold digitSum
    refine sum_congr_bounded _ _ _ _ _ ?_
    refine .allI (.impI ?_)
    have read := digit_product_at (Γ := lt (var 0) (Syn.shift (heightBound p)) :: Γ.map Fm.shift) equalBody
      (Syn.shift p) (Syn.shift w) (Syn.shift k) (var 0)
    have value' : lt (var 0) (Syn.shift (heightBound p)) :: Γ.map Fm.shift ⊢[PRAAx]
        inst2 G (var 0) (pairT (Syn.shift p) (Syn.shift w)) ≐
          exponentDigit (Syn.shift p) (Syn.shift w) (var 0) := by
      simp only [G, inst2, subst_exponentDigit, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ipra_congr (exponentDigit (var 0) (var 1) (var 2) : PTm 3)
        with [fst_pair (Syn.shift p) (Syn.shift w), snd_pair (Syn.shift p) (Syn.shift w), .eqRefl (var 0)]
        using [subst_exponentDigit]
    rw [inst2_dB]
    simp only [Syn.shift, subst_pairT] at read value' ⊢
    refine read.eqTrans (Prf.eqSymm ((congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl _))
      ((congrInst2 G (.eqRefl _) (snd_pair _ _)).eqTrans value')).eqTrans ?_))
    unfold digitProduct
    rw [equal_body_at]
    refine (mul_comm _ _).eqTrans (congrMul (.eqRefl _) ?_)
    refine .orE (eq_or_ne (var 0) (Syn.subst (fun i => var i.succ) k)) ?_ ?_
    · exact (eqb_of_eq Prf.hyp0.eqSymm).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
    · exact (eqb_of_ne (Order.ne_symm Prf.hyp0)).eqTrans (eqb_of_ne Prf.hyp0).eqSymm
  exact spread.eqTrans ((sum_delta G hk).eqTrans (value k))

/-- The weight of a cell is the weight of the child cell of an interlacing word plus the digit of the word at `k`, if
`τ` is the colour of the eliminated row. -/
theorem table_weight_child (adm : Γ ⊢[PRAAx] interlacingFormula (profile S r c) w)
    (bound : Γ ⊢[PRAAx] lt w (wordBound (profile S r c))) (hk : Γ ⊢[PRAAx] lt k (heightBound (profile S r c))) :
    Γ ⊢[PRAAx] tableWeight S c τ k ≐
      tableWeight S (childAddress (profile S r c) w) τ k +
        eqb (entry (rowColours S) r) τ * exponentDigit (profile S r c) w k := by
  have columnsEq : Γ ⊢[PRAAx] columns S ≐ columnCount (profile S r c) := (input_column_count _ _ _ _ _).eqSymm
  exact (child_prefix S r c w τ k (columns S) (le_refl _)).eqTrans
    (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
      ((congrAp2 (sumF (shortenedBody equalBody)) columnsEq (.eqRefl _)).eqTrans
        ((removed_sum equalBody (profile S r c) w k adm bound).eqTrans (select_digit S r c w k hk)))))

end Cell

/-! ## Cells without boxes -/

theorem table_height_le (S c j : PTm n) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] le (tableRowHeight S c j) (TerminalSourceFamilyTable.horizon S) :=
  Order.le_of_lt_succ (bounded_height_at (TerminalSourceFamilyTable.horizon S) (columns S) _ j
    (decoded_heights_bounded _ _ c) hj)

/-- The weight is zero from the height bound on. -/
theorem table_weight_high (S c τ k : PTm n) (hk : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon S) k) :
    Γ ⊢[PRAAx] tableWeight S c τ k ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hj] with [hk] using [subst_weightData, subst_columns, subst_le,
    TerminalSourceFamilyTable.subst_horizon]
  exact (weight_body_at _ _ _ _ (var 0)).eqTrans
    (mul_eq_zero_of_right ((Common.congrSg (le_trans (table_height_le _ _ (var 0) hj) hk)).eqTrans sg_zero))

/-- The weight of the colour of every column is zero at `k = 0`. -/
def weightless (S c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (columns (Syn.shift S)) ⟶
    tableWeight (Syn.shift S) (Syn.shift c) (entry (columnColours (Syn.shift S)) (var 0)) zero ≐ zero)

ipra_subst weightless [subst_up_shift', subst_lt, subst_columns, subst_tableWeight, subst_entry,
  subst_columnColours, ConciseIPRA.PTm.subst_zero]

theorem weightless_at (S c j : PTm n) (h : Γ ⊢[PRAAx] weightless S c) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] tableWeight S c (entry (columnColours S) j) zero ≐ zero := by
  ipra_elim h at j with [hj] using [weightless, subst_columns, subst_tableWeight, subst_entry, subst_columnColours,
    ConciseIPRA.PTm.subst_zero]

private theorem flat_column (S c j : PTm n) (h : Γ ⊢[PRAAx] weightless S c) (hj : Γ ⊢[PRAAx] lt j (columns S)) :
    Γ ⊢[PRAAx] tableRowHeight S c j ≐ zero := by
  have small : Γ ⊢[PRAAx] le (weightTerm S c (entry (columnColours S) j) zero j) zero :=
    le_congr (weight_body_at _ _ _ _ j) (weightless_at S c j h hj)
      (term_le_sum weightBody (x := weightData S c (entry (columnColours S) j) zero) hj)
  refine .orE (zero_or_succ (tableRowHeight S c j)) Prf.hyp0 ?_
  have bit : (tableRowHeight S c j ≐ succ (pred (tableRowHeight S c j))) :: Γ ⊢[PRAAx]
      weightTerm S c (entry (columnColours S) j) zero j ≐ one :=
    (congrMul (eqb_of_eq (.eqRefl _))
      ((Common.congrSg ((monus_zero _).eqTrans Prf.hyp0)).eqTrans (sg_succ _))).eqTrans (one_mul one)
  exact lt_zero_absurd _ (le_congr bit (.eqRefl _) small.wk)

/-- A cell of the table without weight is the cell zero. -/
theorem zero_cell (S c : PTm n) (hc : Γ ⊢[PRAAx] lt c (tableSize S)) (h : Γ ⊢[PRAAx] weightless S c) :
    Γ ⊢[PRAAx] c ≐ zero := by
  have pack := height_pack_decode (TerminalSourceFamilyTable.horizon S) (columns S) c hc
  refine pack.eqSymm.eqTrans ?_
  unfold heightWord
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hj] with [h] using [subst_weightless, subst_columns,
    Foundations.RuntimePermutationWords.subst_data, TerminalSourceHeightWords.subst_decodedHeights,
    TerminalSourceHeightWords.subst_heightRadix, TerminalSourceFamilyTable.subst_horizon]
  rw [Foundations.MixedRadix.inst2_dP]
  exact mul_eq_zero_of_left ((Foundations.RuntimePermutationWords.vector_at _ _ _).eqTrans
    (flat_column _ _ (var 0) h hj))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueColumnSums
