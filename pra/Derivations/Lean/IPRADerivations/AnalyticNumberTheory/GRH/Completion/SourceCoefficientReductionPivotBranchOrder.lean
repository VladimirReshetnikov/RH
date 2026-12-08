import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingProjectedExponent

/-!
# The upper row code of an interlacing word is the word

For a profile `p` and a word `w`, `TerminalBorderingProjectedExponent.upperRowCode p w` is the sum
over the columns `j` of `removed p w j * R ^ shorterHeight p w j`, where `R = exponentRadix p`. A
column loses a box exactly when it has the eliminated colour, a positive height `I + 1`, and fewer
than `digit I` earlier columns of that colour and height, where `digit I` is the digit of `w` at
position `I` in radix `R`.

Statements, for arbitrary terms in an arbitrary context:

* `upper_prefix_eq_cap`: for `w` below `wordBound p`, the sum of the first `J` column terms equals
  the sum over the positions `I` below `heightBound p` of
  `min (digit I) (heightCount p (I + 1) J) * R ^ I`;
* `upper_row_code_eq_word`: if `w` is below `wordBound p` and satisfies the interlacing constraints
  (`interlacingFormula p w`), then `upperRowCode p w` is `w`;
* `upper_row_code_increasing`: `upperRowCode p` is strictly increasing along the enumeration
  `interlacingWords p`.

All three statements are unconditional.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotBranchOrder

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.FiniteGluing (sg_of_ne)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.MixedRadix (inst2_dP)
open LeanProofs.IPRA.Foundations.MixedRadixExpansion (inst2_dgB)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open TerminalBorderingColumns
  (columnCount subst_columnCount heightBound subst_heightBound heightAt subst_heightAt colourAt activeColour
    exponentRadix subst_exponentRadix exponentDigit subst_exponentDigit heightHit subst_heightHit heightCount
    subst_heightCount height_count_zero height_count_succ removed removed_le_one shorterHeight)
open TerminalBorderingProjectedExponent (upperAtom subst_upperAtom upperRowCode)
open TerminalInterlacingWords
  (interlacingCount interlacingWords interlacingFormula wordBound subst_wordBound retained_word_bound
    retained_interlacing interlacing_words_increasing)

open private radixBody code_of_word term_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionRadix

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The terms -/

/-- The digit of `w` at position `I`, capped by the number of columns of the eliminated colour and
height `I + 1` among the first `J`, times the place value of the position. -/
def capTerm (p w J I : PTm n) : PTm n :=
  monus (exponentDigit p w I) (monus (exponentDigit p w I) (heightCount p (succ I) J)) *
    pw (exponentRadix p) I

/-- The change of `capTerm` when column `J` is added. -/
def incTerm (p w J I : PTm n) : PTm n :=
  (heightHit p (succ I) J * sg (monus (exponentDigit p w I) (heightCount p (succ I) J))) *
    pw (exponentRadix p) I

ipra_subst capTerm [subst_exponentDigit, subst_heightCount, subst_exponentRadix]
ipra_subst incTerm [subst_exponentDigit, subst_heightCount, subst_exponentRadix, subst_heightHit]

/-- The summand program of `capSum`. -/
def capBody : PTm 2 := capTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The summand program of `incSum`. -/
def incBody : PTm 2 := incTerm (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- The summand program of `upperPrefix`; it is the summand program of `upperRowCode`. -/
def atomBody : PTm 2 := upperAtom (fstT (var 1)) (sndT (var 1)) (var 0)

/-- The sum of the upper atoms of the first `J` columns. -/
def upperPrefix (p w J : PTm n) : PTm n := ap2 (sumF atomBody) J (pairT p w)

/-- The sum of the capped digits over the positions below the height bound. -/
def capSum (p w J : PTm n) : PTm n := ap2 (sumF capBody) (heightBound p) (pairT p (pairT w J))

/-- The sum of the changes of the capped digits when column `J` is added. -/
def incSum (p w J : PTm n) : PTm n := ap2 (sumF incBody) (heightBound p) (pairT p (pairT w J))

ipra_subst upperPrefix [subst_ap2, subst_pairT]
ipra_subst capSum [subst_ap2, subst_heightBound, subst_pairT]
ipra_subst incSum [subst_ap2, subst_heightBound, subst_pairT]

theorem cap_body_at (p w J I : PTm n) :
    Γ ⊢[PRAAx] inst2 capBody I (pairT p (pairT w J)) ≐ capTerm p w J I := by
  simp only [capBody, inst2, subst_capTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) p (pairT w J)
  ipra_congr (capTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w J), tail.fstE, tail.sndE, .eqRefl I] using [subst_capTerm]

theorem inc_body_at (p w J I : PTm n) :
    Γ ⊢[PRAAx] inst2 incBody I (pairT p (pairT w J)) ≐ incTerm p w J I := by
  simp only [incBody, inst2, subst_incTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) p (pairT w J)
  ipra_congr (incTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w J), tail.fstE, tail.sndE, .eqRefl I] using [subst_incTerm]

theorem atom_body_at (p w j : PTm n) :
    Γ ⊢[PRAAx] inst2 atomBody j (pairT p w) ≐ upperAtom p w j := by
  simp only [atomBody, inst2, subst_upperAtom, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (upperAtom (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p w, snd_pair p w, .eqRefl j]
    using [subst_upperAtom]

/-! ## The capped digit -/

private theorem cap_of_le (d c : PTm n) (h : Γ ⊢[PRAAx] le d c) :
    Γ ⊢[PRAAx] monus d (monus d c) ≐ d := by
  have z : Γ ⊢[PRAAx] monus d c ≐ zero := h
  exact (congrMonus (.eqRefl d) z).eqTrans (monus_zero d)

/-- Raising the cap by a bit `t` raises the capped digit by `t` exactly when the digit exceeds the
old cap. -/
private theorem cap_step (d c t : PTm n) (ht : Γ ⊢[PRAAx] le t one) :
    Γ ⊢[PRAAx] monus d (monus d (c + t)) ≐ monus d (monus d c) + t * sg (monus d c) := by
  refine .orE (lt_or_eq_of_le ht) ?_ ?_
  · have z : (lt t one) :: Γ ⊢[PRAAx] t ≐ zero :=
      le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)
    have same : (lt t one) :: Γ ⊢[PRAAx] c + t ≐ c := (congrAdd (.eqRefl c) z).eqTrans (add_zero c)
    exact (congrMonus (.eqRefl d) (congrMonus (.eqRefl d) same)).eqTrans
      ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (mul_eq_zero_of_left z).eqSymm))
  · have next : (t ≐ one) :: Γ ⊢[PRAAx] c + t ≐ succ c :=
      (congrAdd (.eqRefl c) Prf.hyp0).eqTrans (succ_eq_add_one c).eqSymm
    refine .orE (lt_or_le c d) ?_ ?_
    · have hlt : (lt c d) :: (t ≐ one) :: Γ ⊢[PRAAx] lt c d := Prf.hyp0
      have lhs : (lt c d) :: (t ≐ one) :: Γ ⊢[PRAAx] monus d (monus d (c + t)) ≐ succ c :=
        (congrMonus (.eqRefl d) (congrMonus (.eqRefl d) next.wk)).eqTrans (Common.monus_monus_of_le hlt)
      have positive : (lt c d) :: (t ≐ one) :: Γ ⊢[PRAAx] neg (monus d c ≐ zero) :=
        .impI (le_lt_absurd _ (Prf.hyp0 : _ ⊢[PRAAx] le d c) hlt.wk)
      have rhs : (lt c d) :: (t ≐ one) :: Γ ⊢[PRAAx] monus d (monus d c) + t * sg (monus d c) ≐ succ c :=
        (congrAdd (Common.monus_monus_of_le (le_of_lt hlt))
          ((congrMul Prf.hyp1 (sg_of_ne positive)).eqTrans (one_mul one))).eqTrans (succ_eq_add_one c).eqSymm
      exact lhs.eqTrans rhs.eqSymm
    · have hle : (le d c) :: (t ≐ one) :: Γ ⊢[PRAAx] le d c := Prf.hyp0
      have z : (le d c) :: (t ≐ one) :: Γ ⊢[PRAAx] monus d c ≐ zero := Prf.hyp0
      have lhs := cap_of_le d (c + t) (le_trans hle (le_add_right c t))
      have rhs : (le d c) :: (t ≐ one) :: Γ ⊢[PRAAx] monus d (monus d c) + t * sg (monus d c) ≐ d :=
        (congrAdd (cap_of_le d c hle)
          (mul_eq_zero_of_right ((Common.congrSg z).eqTrans sg_zero))).eqTrans (add_zero d)
      exact lhs.eqTrans rhs.eqSymm

private theorem height_hit_le_one (p h j : PTm n) : Γ ⊢[PRAAx] le (heightHit p h j) one := by
  unfold heightHit
  exact le_congr (.eqRefl _) (one_mul one)
    (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))

/-- Adding column `J` changes the capped digit at position `I` by `incTerm p w J I`. -/
theorem cap_term_succ (p w J I : PTm n) :
    Γ ⊢[PRAAx] capTerm p w (succ J) I ≐ capTerm p w J I + incTerm p w J I := by
  have step := cap_step (Γ := Γ) (exponentDigit p w I) (heightCount p (succ I) J) (heightHit p (succ I) J)
    (height_hit_le_one p (succ I) J)
  have lhs := (congrMonus (.eqRefl (exponentDigit p w I))
    (congrMonus (.eqRefl (exponentDigit p w I)) (height_count_succ (Γ := Γ) p (succ I) J))).eqTrans step
  unfold capTerm incTerm
  exact (congrMul lhs (.eqRefl _)).eqTrans (add_mul _ _ _)

private theorem cap_term_zero (p w I : PTm n) : Γ ⊢[PRAAx] capTerm p w zero I ≐ zero := by
  unfold capTerm
  exact mul_eq_zero_of_left ((congrMonus (.eqRefl _)
    ((congrMonus (.eqRefl _) (height_count_zero p (succ I))).eqTrans (monus_zero _))).eqTrans (monus_self _))

/-! ## The change of the capped digits is the upper atom of the added column -/

private theorem inc_zero_height (p w J I : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] incTerm p w J I ≐ zero := by
  have off : Γ ⊢[PRAAx] heightHit p (succ I) J ≐ zero := by
    unfold heightHit
    exact mul_eq_zero_of_right (eqb_of_ne (.impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans hz.wk))))
  unfold incTerm
  exact mul_eq_zero_of_left (mul_eq_zero_of_left off)

private theorem inc_off (p w J I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀)
    (ne : Γ ⊢[PRAAx] neg (I₀ ≐ I)) : Γ ⊢[PRAAx] incTerm p w J I ≐ zero := by
  have off : Γ ⊢[PRAAx] heightHit p (succ I) J ≐ zero := by
    unfold heightHit
    exact mul_eq_zero_of_right (eqb_of_ne (.impI (.impE ne.wk (succ_inj (hh.wk.eqSymm.eqTrans Prf.hyp0)))))
  unfold incTerm
  exact mul_eq_zero_of_left (mul_eq_zero_of_left off)

/-- At a column of height `I₀ + 1`, the removal bit is the colour test times the comparison of the
digit at `I₀` with the number of earlier columns of the eliminated colour and that height. -/
private theorem removed_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] removed p w J ≐ eqb (colourAt p J) (activeColour p) *
      sg (monus (exponentDigit p w I₀) (heightCount p (succ I₀) J)) := by
  have positive : Γ ⊢[PRAAx] sg (heightAt p J) ≐ one := (Common.congrSg hh).eqTrans (sg_succ I₀)
  have idx : Γ ⊢[PRAAx] monus (heightAt p J) one ≐ I₀ :=
    (congrMonus hh (.eqRefl one)).eqTrans ((succ_monus_succ I₀ zero).eqTrans (monus_zero I₀))
  have dig : Γ ⊢[PRAAx] exponentDigit p w (monus (heightAt p J) one) ≐ exponentDigit p w I₀ := by
    ipra_congr (exponentDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl w, idx]
      using [subst_exponentDigit]
  have cnt : Γ ⊢[PRAAx] heightCount p (heightAt p J) J ≐ heightCount p (succ I₀) J := by
    ipra_congr (heightCount (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, hh, .eqRefl J]
      using [subst_heightCount]
  unfold removed
  exact congrMul ((congrMul positive (.eqRefl _)).eqTrans (one_mul _)) (Common.congrSg (congrMonus dig cnt))

private theorem inc_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] incTerm p w J I₀ ≐ removed p w J * pw (exponentRadix p) I₀ := by
  have hit : Γ ⊢[PRAAx] heightHit p (succ I₀) J ≐ eqb (colourAt p J) (activeColour p) := by
    unfold heightHit
    exact (congrMul (.eqRefl _) (eqb_of_eq hh)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  unfold incTerm
  exact congrMul ((congrMul hit (.eqRefl _)).eqTrans (removed_at_height p w J I₀ hh).eqSymm) (.eqRefl _)

private theorem upper_atom_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] upperAtom p w J ≐ removed p w J * pw (exponentRadix p) I₀ := by
  refine .orE (zero_or_succ (removed p w J)) ?_ ?_
  · unfold upperAtom
    exact (mul_eq_zero_of_left Prf.hyp0).eqTrans (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · have bit : (removed p w J ≐ succ (pred (removed p w J))) :: Γ ⊢[PRAAx] removed p w J ≐ one :=
      le_antisymm (removed_le_one p w J) (le_congr (.eqRefl _) Prf.hyp0.eqSymm (Common.one_le_succ _))
    have short : (removed p w J ≐ succ (pred (removed p w J))) :: Γ ⊢[PRAAx] shorterHeight p w J ≐ I₀ := by
      unfold shorterHeight
      exact (congrMonus hh.wk bit).eqTrans ((succ_monus_succ I₀ zero).eqTrans (monus_zero I₀))
    unfold upperAtom
    exact congrMul (.eqRefl _) (congrAp2 powF short (.eqRefl _))

/-- A word below the word bound has digit zero at every position from the height bound on. -/
private theorem digit_beyond (p w I₀ : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (hI : Γ ⊢[PRAAx] le (heightBound p) I₀) : Γ ⊢[PRAAx] exponentDigit p w I₀ ≐ zero := by
  have base : Γ ⊢[PRAAx] le one (exponentRadix p) := Common.one_le_succ _
  have big : Γ ⊢[PRAAx] lt w (pw (exponentRadix p) I₀) := lt_of_lt_of_le bound (pw_le_pw_exp base hI)
  refine .orE (zero_or_succ (pw (exponentRadix p) I₀)) ?_ ?_
  · exact lt_zero_absurd _ (lt_congr (.eqRefl w) Prf.hyp0 big.wk)
  · have q : (pw (exponentRadix p) I₀ ≐ succ (pred (pw (exponentRadix p) I₀))) :: Γ ⊢[PRAAx]
        quo w (pw (exponentRadix p) I₀) ≐ zero := (Division.div_mod_of_lt Prf.hyp0 big.wk).andE₁
    unfold exponentDigit digit
    exact (congrAp2 remF q (.eqRefl _)).eqTrans (rem_zero _)

private theorem inc_delta (p w J I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] inst2 incBody I (pairT p (pairT w J)) ≐
      inst2 (dB incBody) I (pairT I₀ (pairT p (pairT w J))) := by
  rw [inst2_dB]
  have right : Γ ⊢[PRAAx] eqb (fstT (pairT I₀ (pairT p (pairT w J)))) I *
      inst2 incBody I (sndT (pairT I₀ (pairT p (pairT w J)))) ≐ eqb I₀ I * incTerm p w J I :=
    congrMul (Common.congrEqb (fst_pair _ _) (.eqRefl I))
      ((congrInst2 incBody (.eqRefl I) (snd_pair _ _)).eqTrans (inc_body_at p w J I))
  refine (inc_body_at p w J I).eqTrans (Prf.eqTrans ?_ right.eqSymm)
  refine .orE (eq_or_ne I₀ I) ?_ ?_
  · exact ((congrMul (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
  · exact (inc_off p w J I₀ I hh.wk Prf.hyp0).eqTrans
      (mul_eq_zero_of_right (inc_off p w J I₀ I hh.wk Prf.hyp0)).eqSymm

private theorem inc_sum_zero_height (p w J : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J := by
  have sumZero : Γ ⊢[PRAAx] incSum p w J ≐ zero := by
    unfold incSum
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hI] with [hz] using [subst_pairT, subst_heightAt, subst_heightBound]
    exact (inc_body_at _ _ _ (var 0)).eqTrans (inc_zero_height _ _ _ _ hz)
  have gone : Γ ⊢[PRAAx] removed p w J ≐ zero := by
    unfold removed
    exact mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg hz).eqTrans sg_zero))
  have atomZero : Γ ⊢[PRAAx] upperAtom p w J ≐ zero := by
    unfold upperAtom
    exact mul_eq_zero_of_left gone
  exact sumZero.eqTrans atomZero.eqSymm

private theorem inc_sum_at_height (p w J I₀ : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) : Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J := by
  refine Prf.eqTrans ?_ (upper_atom_at_height p w J I₀ hh).eqSymm
  refine .orE (lt_or_le I₀ (heightBound p)) ?_ ?_
  · have hh' : (lt I₀ (heightBound p)) :: Γ ⊢[PRAAx] heightAt p J ≐ succ I₀ := hh.wk
    have spread : (lt I₀ (heightBound p)) :: Γ ⊢[PRAAx] incSum p w J ≐
        ap2 (sumF (dB incBody)) (heightBound p) (pairT I₀ (pairT p (pairT w J))) := by
      unfold incSum
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [hI] with [hh'] using [subst_pairT, subst_heightAt, subst_heightBound]
      exact inc_delta _ _ _ _ (var 0) hh'
    exact spread.eqTrans ((sum_delta incBody Prf.hyp0).eqTrans
      ((inc_body_at p w J I₀).eqTrans (inc_at_height p w J I₀ hh')))
  · have hh' : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] heightAt p J ≐ succ I₀ := hh.wk
    have beyond : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] le (heightBound p) I₀ := Prf.hyp0
    have sumZero : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] incSum p w J ≐ zero := by
      unfold incSum
      refine sum_zero_of_bounded _ _ _ ?_
      ipra_enter [hI] with [hh', beyond] using [subst_pairT, subst_heightAt, subst_heightBound]
      exact (inc_body_at _ _ _ (var 0)).eqTrans (inc_off _ _ _ _ (var 0) hh'
        (.impI (lt_irrefl _ _ (lt_of_lt_of_le (lt_congr Prf.hyp0.eqSymm (.eqRefl _) hI.wk) beyond.wk))))
    have noDigit := digit_beyond p w I₀ bound.wk beyond
    have gone : (le (heightBound p) I₀) :: Γ ⊢[PRAAx] removed p w J ≐ zero :=
      (removed_at_height p w J I₀ hh').eqTrans (mul_eq_zero_of_right
        ((Common.congrSg ((congrMonus noDigit (.eqRefl _)).eqTrans (zero_monus _))).eqTrans sg_zero))
    exact sumZero.eqTrans (mul_eq_zero_of_left gone).eqSymm

/-- The changes of the capped digits when column `J` is added sum to the upper atom of the column. -/
theorem inc_sum_eq_atom (p w J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J := by
  refine .orE (zero_or_succ (heightAt p J)) ?_ ?_
  · exact inc_sum_zero_height p w J Prf.hyp0
  · exact inc_sum_at_height p w J (pred (heightAt p J)) bound.wk Prf.hyp0

/-! ## The induction over the columns -/

private theorem upper_prefix_succ (p w J : PTm n) :
    Γ ⊢[PRAAx] upperPrefix p w (succ J) ≐ upperPrefix p w J + upperAtom p w J :=
  (sum_succ' atomBody J (pairT p w)).eqTrans (congrAdd (.eqRefl _) (atom_body_at p w J))

private theorem cap_sum_succ (p w J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] capSum p w (succ J) ≐ capSum p w J + upperAtom p w J := by
  have pointwise : Γ ⊢[PRAAx] capSum p w (succ J) ≐
      ap2 (sumF (addBody capBody incBody)) (heightBound p) (pairT p (pairT w J)) := by
    unfold capSum
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hI] using [subst_pairT, subst_heightBound, ConciseIPRA.PTm.subst_succ]
    rw [inst2_addBody]
    exact (cap_body_at _ _ _ (var 0)).eqTrans ((cap_term_succ _ _ _ (var 0)).eqTrans
      (congrAdd (cap_body_at _ _ _ (var 0)).eqSymm (inc_body_at _ _ _ (var 0)).eqSymm))
  exact pointwise.eqTrans ((sum_add capBody incBody _ _).eqTrans
    (congrAdd (.eqRefl _) (inc_sum_eq_atom p w J bound)))

private theorem cap_sum_zero (p w : PTm n) : Γ ⊢[PRAAx] capSum p w zero ≐ zero := by
  unfold capSum
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hI] using [subst_pairT, subst_heightBound, ConciseIPRA.PTm.subst_zero]
  exact (cap_body_at _ _ _ (var 0)).eqTrans (cap_term_zero _ _ (var 0))

/-- For a word below the word bound, the upper atoms of the first `J` columns sum to the capped
digits of the word, weighted by their place values. -/
theorem upper_prefix_eq_cap (p w J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] upperPrefix p w J ≐ capSum p w J := by
  ipra_qfind_at J with (upperPrefix (Syn.shift p) (Syn.shift w) (var 0) ≐
    capSum (Syn.shift p) (Syn.shift w) (var 0)) [subst_upperPrefix, subst_capSum]
  · exact (sum_zero _ _).eqTrans (cap_sum_zero p w).eqSymm
  · ipra_step [ih] with [bound] using [subst_wordBound, subst_upperPrefix, subst_capSum]
    exact (upper_prefix_succ _ _ _).eqTrans
      ((congrAdd ih (.eqRefl _)).eqTrans (cap_sum_succ _ _ _ bound).eqSymm)

/-! ## The word from its digits -/

/-- Every digit of `w` below the height bound is at most the number of columns of the eliminated
colour and the corresponding height. This is the formula of the interlacing constraints. -/
def digitsCapped (p w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (heightBound p)) ⟶
    le (exponentDigit (Syn.shift p) (Syn.shift w) (var 0))
      (heightCount (Syn.shift p) (succ (var 0)) (Syn.shift (columnCount p))))

ipra_subst digitsCapped [subst_up_shift', subst_lt, subst_le, subst_heightBound, subst_exponentDigit,
  subst_heightCount, subst_columnCount]

theorem digits_capped_of_interlacing (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w) :
    Γ ⊢[PRAAx] digitsCapped p w := adm

theorem digits_capped_at (p w I : PTm n) (h : Γ ⊢[PRAAx] digitsCapped p w)
    (hI : Γ ⊢[PRAAx] lt I (heightBound p)) :
    Γ ⊢[PRAAx] le (exponentDigit p w I) (heightCount p (succ I) (columnCount p)) := by
  ipra_elim h at I with [hI] using [digitsCapped, subst_exponentDigit, subst_heightCount, subst_columnCount]

private theorem cap_term_full (p w I : PTm n)
    (h : Γ ⊢[PRAAx] le (exponentDigit p w I) (heightCount p (succ I) (columnCount p))) :
    Γ ⊢[PRAAx] capTerm p w (columnCount p) I ≐ digit (exponentRadix p) w I * pw (exponentRadix p) I := by
  unfold capTerm
  exact congrMul (cap_of_le _ _ h) (.eqRefl _)

private theorem cap_sum_full (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w)
    (bound : Γ ⊢[PRAAx] lt w (wordBound p)) : Γ ⊢[PRAAx] capSum p w (columnCount p) ≐ w := by
  have capped := digits_capped_of_interlacing p w adm
  have hw : Γ ⊢[PRAAx] lt w (pw (exponentRadix p) (heightBound p)) := bound
  refine Prf.eqTrans ?_ (code_of_word (exponentRadix p) (heightBound p) w (Order.lt_succ_of_le (zero_le _)) hw)
  unfold capSum
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hI] with [capped] using [subst_digitsCapped, subst_pairT, subst_heightBound, subst_columnCount,
    subst_exponentRadix]
  rw [inst2_dP, inst2_dgB]
  exact (cap_body_at _ _ _ (var 0)).eqTrans
    ((cap_term_full _ _ (var 0) (digits_capped_at _ _ _ capped hI)).eqTrans (term_at (var 0) _ _).eqSymm)

/-! ## The main statements -/

/-- The upper row code of a word that is below the word bound and satisfies the interlacing
constraints is the word itself. -/
theorem upper_row_code_eq_word (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w)
    (bound : Γ ⊢[PRAAx] lt w (wordBound p)) : Γ ⊢[PRAAx] upperRowCode p w ≐ w := by
  have sum : Γ ⊢[PRAAx] upperPrefix p w (columnCount p) ≐ w :=
    (upper_prefix_eq_cap p w (columnCount p) bound).eqTrans (cap_sum_full p w adm bound)
  exact sum

/-- The upper row code is strictly increasing along the enumeration of the interlacing words. -/
theorem upper_row_code_increasing (p z z' : PTm n) (hz : Γ ⊢[PRAAx] lt z z')
    (hz' : Γ ⊢[PRAAx] lt z' (interlacingCount p)) :
    Γ ⊢[PRAAx] lt (upperRowCode p (entry (interlacingWords p) z))
      (upperRowCode p (entry (interlacingWords p) z')) := by
  have hzc : Γ ⊢[PRAAx] lt z (interlacingCount p) := lt_of_lt_of_le hz (le_of_lt hz')
  exact lt_congr
    (upper_row_code_eq_word p _ (retained_interlacing p z hzc) (retained_word_bound p z hzc)).eqSymm
    (upper_row_code_eq_word p _ (retained_interlacing p z' hz') (retained_word_bound p z' hz')).eqSymm
    (interlacing_words_increasing p z z' hz hz')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotBranchOrder
