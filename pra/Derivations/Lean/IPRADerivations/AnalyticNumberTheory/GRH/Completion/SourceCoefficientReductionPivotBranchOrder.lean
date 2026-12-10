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
  (columnCount heightBound heightAt colourAt activeColour exponentRadix exponentDigit heightHit heightCount
    height_count_zero height_count_succ removed removed_le_one shorterHeight)
open TerminalBorderingProjectedExponent (upperAtom upperRowCode)
open TerminalInterlacingWords
  (interlacingCount interlacingWords interlacingFormula wordBound retained_word_bound retained_interlacing
    interlacing_words_increasing)

open private radixBody code_of_word term_at from
  IPRADerivations.Foundations.RadixUniqueness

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

ipra_subst capTerm
ipra_subst incTerm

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

ipra_subst upperPrefix
ipra_subst capSum
ipra_subst incSum

theorem cap_body_at (p w J I : PTm n) :
    Γ ⊢[PRAAx] inst2 capBody I (pairT p (pairT w J)) ≐ capTerm p w J I := by
  simp only [capBody, inst2]
  have tail := snd_pair (Γ := Γ) p (pairT w J)
  ipra_congr (capTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w J), tail.fstE, tail.sndE, .eqRefl I]

theorem inc_body_at (p w J I : PTm n) :
    Γ ⊢[PRAAx] inst2 incBody I (pairT p (pairT w J)) ≐ incTerm p w J I := by
  simp only [incBody, inst2]
  have tail := snd_pair (Γ := Γ) p (pairT w J)
  ipra_congr (incTerm (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair p (pairT w J), tail.fstE, tail.sndE, .eqRefl I]

theorem atom_body_at (p w j : PTm n) :
    Γ ⊢[PRAAx] inst2 atomBody j (pairT p w) ≐ upperAtom p w j := by
  simp only [atomBody, inst2]
  ipra_congr (upperAtom (var 0) (var 1) (var 2) : PTm 3) with [fst_pair p w, snd_pair p w, .eqRefl j]

/-! ## The capped digit -/

private theorem cap_of_le (d c : PTm n) (h : Γ ⊢[PRAAx] le d c) :
    Γ ⊢[PRAAx] monus d (monus d c) ≐ d :=
  (congrMonus (.eqRefl d) h).eqTrans (monus_zero d)

/-- Raising the cap by a bit `t` raises the capped digit by `t` exactly when the digit exceeds the
old cap. -/
private theorem cap_step (d c t : PTm n) (ht : Γ ⊢[PRAAx] le t one) :
    Γ ⊢[PRAAx] monus d (monus d (c + t)) ≐ monus d (monus d c) + t * sg (monus d c) := by
  refine .orE (lt_or_eq_of_le ht) ?_ ?_
  · have z := le_antisymm (Order.le_of_lt_succ (Prf.hyp0 (φ := lt t one) (Γ := Γ))) (zero_le _)
    have same := (congrAdd (.eqRefl c) z).eqTrans (add_zero c)
    exact (congrMonus (.eqRefl d) (congrMonus (.eqRefl d) same)).eqTrans
      ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) (mul_eq_zero_of_left z).eqSymm))
  · have next := (congrAdd (.eqRefl c) (Prf.hyp0 (φ := t ≐ one) (Γ := Γ))).eqTrans (succ_eq_add_one c).eqSymm
    refine .orE (lt_or_le c d) ?_ ?_
    · have hlt : lt c d :: (t ≐ one) :: Γ ⊢[PRAAx] lt c d := Prf.hyp0
      have positive : _ ⊢[PRAAx] neg (monus d c ≐ zero) :=
        .impI (le_lt_absurd _ (Prf.hyp0 (φ := le d c) (Γ := lt c d :: (t ≐ one) :: Γ)) hlt.wk)
      exact ((congrMonus (.eqRefl d) (congrMonus (.eqRefl d) next.wk)).eqTrans (Common.monus_monus_of_le hlt)).eqTrans
        ((congrAdd (Common.monus_monus_of_le (le_of_lt hlt))
          ((congrMul Prf.hyp1 (sg_of_ne positive)).eqTrans (one_mul one))).eqTrans
          (succ_eq_add_one c).eqSymm).eqSymm
    · have hle : le d c :: (t ≐ one) :: Γ ⊢[PRAAx] le d c := Prf.hyp0
      have lhs := cap_of_le d (c + t) (le_trans hle (le_add_right c t))
      have rhs := (congrAdd (cap_of_le d c hle)
        (mul_eq_zero_of_right (a := t) ((Common.congrSg hle).eqTrans sg_zero))).eqTrans (add_zero d)
      exact lhs.eqTrans rhs.eqSymm

private theorem height_hit_le_one (p h j : PTm n) : Γ ⊢[PRAAx] le (heightHit p h j) one :=
  le_congr (.eqRefl _) (one_mul one) (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.eqb_le_one _ _))

/-- Adding column `J` changes the capped digit at position `I` by `incTerm p w J I`. -/
theorem cap_term_succ (p w J I : PTm n) :
    Γ ⊢[PRAAx] capTerm p w (succ J) I ≐ capTerm p w J I + incTerm p w J I :=
  let step := cap_step (Γ := Γ) (exponentDigit p w I) (heightCount p (succ I) J) (heightHit p (succ I) J)
    (height_hit_le_one p (succ I) J)
  (congrMul ((congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (height_count_succ (Γ := Γ) p (succ I) J))).eqTrans
    step) (.eqRefl _)).eqTrans (add_mul _ _ _)

private theorem cap_term_zero (p w I : PTm n) : Γ ⊢[PRAAx] capTerm p w zero I ≐ zero :=
  mul_eq_zero_of_left ((congrMonus (.eqRefl _)
    ((congrMonus (.eqRefl _) (height_count_zero p (succ I))).eqTrans (monus_zero _))).eqTrans (monus_self _))

/-! ## The change of the capped digits is the upper atom of the added column -/

private theorem inc_zero_height (p w J I : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] incTerm p w J I ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right
    (eqb_of_ne (.impI (succ_ne_zero' _ (Prf.hyp0.eqSymm.eqTrans hz.wk))))))

private theorem inc_off (p w J I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀)
    (ne : Γ ⊢[PRAAx] neg (I₀ ≐ I)) : Γ ⊢[PRAAx] incTerm p w J I ≐ zero :=
  mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right
    (eqb_of_ne (.impI (.impE ne.wk (succ_inj (hh.wk.eqSymm.eqTrans Prf.hyp0)))))))

/-- At a column of height `I₀ + 1`, the removal bit is the colour test times the comparison of the
digit at `I₀` with the number of earlier columns of the eliminated colour and that height. -/
private theorem removed_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] removed p w J ≐ eqb (colourAt p J) (activeColour p) *
      sg (monus (exponentDigit p w I₀) (heightCount p (succ I₀) J)) := by
  have positive := (Common.congrSg hh).eqTrans (sg_succ I₀)
  have idx := (congrMonus hh (.eqRefl one)).eqTrans ((succ_monus_succ I₀ zero).eqTrans (monus_zero I₀))
  have dig : Γ ⊢[PRAAx] exponentDigit p w (monus (heightAt p J) one) ≐ exponentDigit p w I₀ := by
    ipra_congr (exponentDigit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, .eqRefl w, idx]
  have cnt : Γ ⊢[PRAAx] heightCount p (heightAt p J) J ≐ heightCount p (succ I₀) J := by
    ipra_congr (heightCount (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p, hh, .eqRefl J]
  exact congrMul ((congrMul positive (.eqRefl _)).eqTrans (one_mul _)) (Common.congrSg (congrMonus dig cnt))

private theorem inc_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] incTerm p w J I₀ ≐ removed p w J * pw (exponentRadix p) I₀ :=
  let hit := (congrMul (.eqRefl _) (eqb_of_eq hh)).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  congrMul ((congrMul hit (.eqRefl _)).eqTrans (removed_at_height p w J I₀ hh).eqSymm) (.eqRefl _)

private theorem upper_atom_at_height (p w J I₀ : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] upperAtom p w J ≐ removed p w J * pw (exponentRadix p) I₀ := by
  refine .orE (zero_or_succ (removed p w J)) ?_ ?_
  · exact (mul_eq_zero_of_left Prf.hyp0).eqTrans (mul_eq_zero_of_left Prf.hyp0).eqSymm
  · have bit := le_antisymm (removed_le_one p w J) (le_congr (.eqRefl _)
      (Prf.hyp0 (φ := removed p w J ≐ succ (pred (removed p w J))) (Γ := Γ)).eqSymm (Common.one_le_succ _))
    have short := (congrMonus hh.wk bit).eqTrans ((succ_monus_succ I₀ zero).eqTrans (monus_zero I₀))
    exact congrMul (.eqRefl _) (congrAp2 powF short (.eqRefl _))

/-- A word below the word bound has digit zero at every position from the height bound on. -/
private theorem digit_beyond (p w I₀ : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (hI : Γ ⊢[PRAAx] le (heightBound p) I₀) : Γ ⊢[PRAAx] exponentDigit p w I₀ ≐ zero :=
  let big := lt_of_lt_of_le bound (pw_le_pw_exp (Common.one_le_succ _) hI)
  .orE (zero_or_succ (pw (exponentRadix p) I₀))
    (lt_zero_absurd _ (lt_congr (.eqRefl w) Prf.hyp0 big.wk))
    ((congrAp2 remF (Division.div_mod_of_lt Prf.hyp0 big.wk).andE₁ (.eqRefl _)).eqTrans (rem_zero _))

private theorem inc_delta (p w J I₀ I : PTm n) (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) :
    Γ ⊢[PRAAx] inst2 incBody I (pairT p (pairT w J)) ≐
      inst2 (dB incBody) I (pairT I₀ (pairT p (pairT w J))) := by
  rw [inst2_dB]
  have right := congrMul (Common.congrEqb (fst_pair (Γ := Γ) I₀ (pairT p (pairT w J))) (.eqRefl I))
    ((congrInst2 incBody (.eqRefl I) (snd_pair I₀ (pairT p (pairT w J)))).eqTrans (inc_body_at p w J I))
  refine (inc_body_at p w J I).eqTrans (Prf.eqTrans ?_ right.eqSymm)
  exact .orE (eq_or_ne I₀ I)
    ((congrMul (eqb_of_eq Prf.hyp0) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
    ((inc_off p w J I₀ I hh.wk Prf.hyp0).eqTrans
      (mul_eq_zero_of_right (inc_off p w J I₀ I hh.wk Prf.hyp0)).eqSymm)

private theorem inc_sum_zero_height (p w J : PTm n) (hz : Γ ⊢[PRAAx] heightAt p J ≐ zero) :
    Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J := by
  have sumZero : Γ ⊢[PRAAx] incSum p w J ≐ zero := by
    unfold incSum
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hI] with [hz]
    exact (inc_body_at _ _ _ (var 0)).eqTrans (inc_zero_height _ _ _ _ hz)
  have gone : Γ ⊢[PRAAx] removed p w J ≐ zero :=
    mul_eq_zero_of_left (mul_eq_zero_of_left ((Common.congrSg hz).eqTrans sg_zero))
  exact sumZero.eqTrans (mul_eq_zero_of_left gone).eqSymm

private theorem inc_sum_at_height (p w J I₀ : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p))
    (hh : Γ ⊢[PRAAx] heightAt p J ≐ succ I₀) : Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J := by
  refine Prf.eqTrans ?_ (upper_atom_at_height p w J I₀ hh).eqSymm
  refine .orE (lt_or_le I₀ (heightBound p)) ?_ ?_
  · have hh' := hh.wk (ψ := lt I₀ (heightBound p))
    have spread : (lt I₀ (heightBound p)) :: Γ ⊢[PRAAx] incSum p w J ≐
        ap2 (sumF (dB incBody)) (heightBound p) (pairT I₀ (pairT p (pairT w J))) := by
      unfold incSum
      refine sum_congr_bounded _ _ _ _ _ ?_
      ipra_enter [hI] with [hh']
      exact inc_delta _ _ _ _ (var 0) hh'
    exact spread.eqTrans ((sum_delta incBody Prf.hyp0).eqTrans
      ((inc_body_at p w J I₀).eqTrans (inc_at_height p w J I₀ hh')))
  · have beyond : le (heightBound p) I₀ :: Γ ⊢[PRAAx] le (heightBound p) I₀ := Prf.hyp0
    have hh' := hh.wk (ψ := le (heightBound p) I₀)
    have sumZero : le (heightBound p) I₀ :: Γ ⊢[PRAAx] incSum p w J ≐ zero := by
      unfold incSum
      refine sum_zero_of_bounded _ _ _ ?_
      ipra_enter [hI] with [hh', beyond]
      exact (inc_body_at _ _ _ (var 0)).eqTrans (inc_off _ _ _ _ (var 0) hh'
        (.impI (lt_irrefl _ _ (lt_of_lt_of_le (lt_congr Prf.hyp0.eqSymm (.eqRefl _) hI.wk) beyond.wk))))
    have gone := (removed_at_height p w J I₀ hh').eqTrans (mul_eq_zero_of_right ((Common.congrSg
      ((congrMonus (digit_beyond p w I₀ bound.wk beyond) (.eqRefl _)).eqTrans (zero_monus _))).eqTrans sg_zero))
    exact sumZero.eqTrans (mul_eq_zero_of_left gone).eqSymm

/-- The changes of the capped digits when column `J` is added sum to the upper atom of the column. -/
theorem inc_sum_eq_atom (p w J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] incSum p w J ≐ upperAtom p w J :=
  .orE (zero_or_succ (heightAt p J)) (inc_sum_zero_height p w J Prf.hyp0)
    (inc_sum_at_height p w J (pred (heightAt p J)) bound.wk Prf.hyp0)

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
    ipra_enter [hI]
    rw [inst2_addBody]
    exact (cap_body_at _ _ _ (var 0)).eqTrans ((cap_term_succ _ _ _ (var 0)).eqTrans
      (congrAdd (cap_body_at _ _ _ (var 0)).eqSymm (inc_body_at _ _ _ (var 0)).eqSymm))
  exact pointwise.eqTrans ((sum_add capBody incBody _ _).eqTrans
    (congrAdd (.eqRefl _) (inc_sum_eq_atom p w J bound)))

private theorem cap_sum_zero (p w : PTm n) : Γ ⊢[PRAAx] capSum p w zero ≐ zero := by
  unfold capSum
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [hI]
  exact (cap_body_at _ _ _ (var 0)).eqTrans (cap_term_zero _ _ (var 0))

/-- For a word below the word bound, the upper atoms of the first `J` columns sum to the capped
digits of the word, weighted by their place values. -/
theorem upper_prefix_eq_cap (p w J : PTm n) (bound : Γ ⊢[PRAAx] lt w (wordBound p)) :
    Γ ⊢[PRAAx] upperPrefix p w J ≐ capSum p w J := by
  ipra_qfind_at J with (upperPrefix (Syn.shift p) (Syn.shift w) (var 0) ≐
    capSum (Syn.shift p) (Syn.shift w) (var 0))
  · exact (sum_zero _ _).eqTrans (cap_sum_zero p w).eqSymm
  · ipra_step [ih] with [bound]
    exact (upper_prefix_succ _ _ _).eqTrans
      ((congrAdd ih (.eqRefl _)).eqTrans (cap_sum_succ _ _ _ bound).eqSymm)

/-! ## The word from its digits -/

/-- Every digit of `w` below the height bound is at most the number of columns of the eliminated
colour and the corresponding height. This is the formula of the interlacing constraints. -/
def digitsCapped (p w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (heightBound p)) ⟶
    le (exponentDigit (Syn.shift p) (Syn.shift w) (var 0))
      (heightCount (Syn.shift p) (succ (var 0)) (Syn.shift (columnCount p))))

ipra_subst digitsCapped [subst_up_shift']

theorem digits_capped_of_interlacing (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w) :
    Γ ⊢[PRAAx] digitsCapped p w := adm

theorem digits_capped_at (p w I : PTm n) (h : Γ ⊢[PRAAx] digitsCapped p w)
    (hI : Γ ⊢[PRAAx] lt I (heightBound p)) :
    Γ ⊢[PRAAx] le (exponentDigit p w I) (heightCount p (succ I) (columnCount p)) := by
  ipra_elim h at I with [hI] using [digitsCapped]

private theorem cap_sum_full (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w)
    (bound : Γ ⊢[PRAAx] lt w (wordBound p)) : Γ ⊢[PRAAx] capSum p w (columnCount p) ≐ w := by
  have capped := digits_capped_of_interlacing p w adm
  refine Prf.eqTrans ?_ (code_of_word (exponentRadix p) (heightBound p) w (Order.lt_succ_of_le (zero_le _)) bound)
  unfold capSum
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hI] with [capped]
  rw [inst2_dP, inst2_dgB]
  exact (cap_body_at _ _ _ (var 0)).eqTrans
    ((congrMul (cap_of_le _ _ (digits_capped_at _ _ _ capped hI)) (.eqRefl _)).eqTrans (term_at (var 0) _ _).eqSymm)

/-! ## The main statements -/

/-- The upper row code of a word that is below the word bound and satisfies the interlacing
constraints is the word itself. -/
theorem upper_row_code_eq_word (p w : PTm n) (adm : Γ ⊢[PRAAx] interlacingFormula p w)
    (bound : Γ ⊢[PRAAx] lt w (wordBound p)) : Γ ⊢[PRAAx] upperRowCode p w ≐ w :=
  (upper_prefix_eq_cap p w (columnCount p) bound).eqTrans (cap_sum_full p w adm bound)

/-- The upper row code is strictly increasing along the enumeration of the interlacing words. -/
theorem upper_row_code_increasing (p z z' : PTm n) (hz : Γ ⊢[PRAAx] lt z z')
    (hz' : Γ ⊢[PRAAx] lt z' (interlacingCount p)) :
    Γ ⊢[PRAAx] lt (upperRowCode p (entry (interlacingWords p) z))
      (upperRowCode p (entry (interlacingWords p) z')) :=
  let hzc := lt_of_lt_of_le hz (le_of_lt hz')
  lt_congr
    (upper_row_code_eq_word p _ (retained_interlacing p z hzc) (retained_word_bound p z hzc)).eqSymm
    (upper_row_code_eq_word p _ (retained_interlacing p z' hz') (retained_word_bound p z' hz')).eqSymm
    (interlacing_words_increasing p z z' hz hz')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotBranchOrder
