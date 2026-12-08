import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDigits
import IPRADerivations.Foundations.RuntimeAdjacentPermutationSwap

/-!
# The address of a determinant word with one column lowered

Let `E` be a label matrix that pairs the row list `R` with the column ordinals on the block `m`
(`pairedPrefix E R m`), so that the address of a word `w` at the radix `b` is
`Σ_{i < m} b ^ pairT R[w_i] i`. For a column ordinal `k` put `lower k i = k` if `i = k + 1` and
`lower k i = i` otherwise, and

    lowAddress R b m w k = Σ_{i < m} b ^ pairT R[w_i] (lower k i).

This is the degree of the monomial of the word in the determinant whose column `k + 1` is replaced
by the column `k`.

Proved, for arbitrary terms in an arbitrary context:

* `sum_single_change`: two bounded sums whose summands agree except at one index `j` below the
  bound differ by the two summands at `j`;
* `address_low`: for `k + 1 < m` and `s = R[w_{k+1}]`,
  `termAddress E b m w m + b ^ pairT s k = lowAddress R b m w k + b ^ pairT s (k + 1)`;
* `low_swap`: for `k + 1 < m` the lowered address of the word with the positions `k` and `k + 1`
  exchanged is the lowered address of the word;
* `label_powers_ordered`: at a positive radix `b ^ pairT a k ≤ b ^ pairT a (k + 1)`, so the shift
  `b ^ pairT a (k + 1) - b ^ pairT a k` of the column-raising derivation is the difference of the
  two degrees;
* `low_of_shifted`, `shifted_of_low`: for `k + 1 < m` at a positive radix,
  `termAddress E b m w m = d + (b ^ pairT s (k + 1) - b ^ pairT s k)` if and only if
  `lowAddress R b m w k = d`;
* `address_digit`, `address_digit_absent`: at the radix `succ T` with `m ≤ T`, if all rows of `R`
  are below `q`, the digit of the address at the label `pairT a (k + 1)`, `a < q`, is the bit
  `eqb R[w_{k+1}] a` if `k + 1 < m` and is zero if `m ≤ k + 1`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiLowAddress

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (tau tau_left tau_right tau_other tau_congr swapWord subst_swapWord swapped_digit sumSwapBody sum_swap_body_at
    adjacent_sum digit_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingKronecker (labelRange labelCounts label_power_sum_congr label_count_at_column label_count_at)
open TerminalFillingPolynomialMinor
  (selectedLabelWord subst_selectedLabelWord selected_label_at termAddress term_address_as_label_power_sum
    term_address_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Two sums that differ at one index -/

/-- The summands `f` with the data `x` and `g` with the data `y` agree at every index below `m`
other than `j`. -/
def agreeExcept (f g : PTm 2) (x y m j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ Syn.shift j) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))

ipra_subst agreeExcept [subst_up_shift', subst_lt, subst_neg, Syn.subst_shift, Syn.shift_subst]

theorem agree_except_at (f g : PTm 2) (x y m j i : PTm n) (h : Γ ⊢[PRAAx] agreeExcept f g x y m j)
    (hi : Γ ⊢[PRAAx] lt i m) (hne : Γ ⊢[PRAAx] neg (i ≐ j)) : Γ ⊢[PRAAx] inst2 f i x ≐ inst2 g i y := by
  ipra_elim h at i with [hi, hne] using [agreeExcept, subst_neg]

private theorem prefix_agree (f g : PTm 2) (x y m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] agreeExcept f g x y m j) : Γ ⊢[PRAAx] ap2 (sumF f) j x ≐ ap2 (sumF g) j y := by
  apply sum_congr_bounded
  ipra_enter [hi] with [hj, h] using [subst_agreeExcept]
  exact agree_except_at f g _ _ _ _ (var 0) h (lt_of_lt_of_le hi (le_of_lt hj)) (Common.ne_of_lt hi)

private theorem tail_agree (f g : PTm 2) (x y m j t : PTm n) (span : Γ ⊢[PRAAx] m ≐ j + one + t)
    (h : Γ ⊢[PRAAx] agreeExcept f g x y m j) :
    Γ ⊢[PRAAx] ap2 (sumF (offB f)) t (pairT (j + one) x) ≐ ap2 (sumF (offB g)) t (pairT (j + one) y) := by
  apply sum_congr_bounded
  ipra_enter [hi] with [span, h] using [subst_agreeExcept, subst_pairT, PTm.subst_add, one]
  have inside : lt (var 0) (Syn.shift t) :: Γ.map Fm.shift ⊢[PRAAx]
      lt (Syn.shift j + one + var 0) (Syn.shift m) :=
    lt_congr (.eqRefl _) span.eqSymm
      (le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl (Syn.shift j + one)) hi))
  have other : lt (var 0) (Syn.shift t) :: Γ.map Fm.shift ⊢[PRAAx]
      neg (Syn.shift j + one + var 0 ≐ Syn.shift j) :=
    Order.ne_symm (Common.ne_of_lt (le_congr (.eqRefl _) (by ipra_ring)
      (le_add_right (succ (Syn.shift j)) (var 0))))
  exact (inst2_offB_pair f (var 0) _ _).eqTrans
    ((agree_except_at f g _ _ _ _ _ h inside other).eqTrans (inst2_offB_pair g (var 0) _ _).eqSymm)

private theorem middle_term (f : PTm 2) (x j : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (offB f)) one (pairT j x) ≐ inst2 f j x :=
  (sum_singleton (offB f) (pairT j x)).eqTrans
    ((inst2_offB_pair f zero j x).eqTrans (congrInst2 f (add_zero j) (.eqRefl x)))

/-- Two bounded sums whose summands agree at every index below the bound other than `j < m`:
exchanging the two summands at `j` makes them equal. -/
theorem sum_single_change (f g : PTm 2) (x y m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m)
    (h : Γ ⊢[PRAAx] agreeExcept f g x y m j) :
    Γ ⊢[PRAAx] ap2 (sumF f) m x + inst2 g j y ≐ ap2 (sumF g) m y + inst2 f j x := by
  let t := monus m (succ j)
  have span : Γ ⊢[PRAAx] m ≐ j + one + t := (eq_add_of_le hj).eqTrans (by ipra_ring)
  have left : Γ ⊢[PRAAx] ap2 (sumF f) m x ≐
      ap2 (sumF f) j x + inst2 f j x + ap2 (sumF (offB f)) t (pairT (j + one) x) :=
    (congrAp2 (sumF f) span (.eqRefl _)).eqTrans
      ((sum_split₃ f j one t x).eqTrans (congrAdd (congrAdd (.eqRefl _) (middle_term f x j)) (.eqRefl _)))
  have right : Γ ⊢[PRAAx] ap2 (sumF g) m y ≐
      ap2 (sumF f) j x + inst2 g j y + ap2 (sumF (offB f)) t (pairT (j + one) x) :=
    (congrAp2 (sumF g) span (.eqRefl _)).eqTrans
      ((sum_split₃ g j one t y).eqTrans
        (congrAdd (congrAdd (prefix_agree f g x y m j hj h).eqSymm (middle_term g y j))
          (tail_agree f g x y m j t span h).eqSymm))
  refine withEq left fun a => withEq right fun b => ?_
  apply deriveNat
  ipra_simps
  rw [a, b]
  ring

/-! ## The lowered column ordinal -/

/-- The column ordinal `j` with `k + 1` replaced by `k`. -/
def lower (k j : PTm n) : PTm n := sel (eqb j (succ k)) k j

ipra_subst lower [sel]

theorem lower_congr {k k' j j' : PTm n} (hk : Γ ⊢[PRAAx] k ≐ k') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] lower k j ≐ lower k' j' := by
  ipra_congr (lower (var 0) (var 1) : PTm 2) with [hk, hj]

theorem lower_at (k : PTm n) : Γ ⊢[PRAAx] lower k (succ k) ≐ k := sel_one (eqb_of_eq (.eqRefl _))

theorem lower_other (k j : PTm n) (h : Γ ⊢[PRAAx] neg (j ≐ succ k)) : Γ ⊢[PRAAx] lower k j ≐ j :=
  sel_zero (eqb_of_ne h)

/-- Exchanging `k` and `k + 1` before lowering does not change the lowered ordinal. -/
theorem lower_tau (k i : PTm n) : Γ ⊢[PRAAx] lower k (tau k i) ≐ lower k i := by
  have below : Γ ⊢[PRAAx] neg (k ≐ succ k) := Common.ne_of_lt (le_refl (succ k))
  refine .orE (eq_or_ne i k) ?_ ?_
  · have hi : (i ≐ k) :: Γ ⊢[PRAAx] i ≐ k := Prf.hyp0
    exact (lower_congr (.eqRefl k) ((tau_congr (.eqRefl k) hi).eqTrans (tau_left k))).eqTrans
      ((lower_at k).eqTrans ((lower_other k k below.wk).eqSymm.eqTrans (lower_congr (.eqRefl k) hi.eqSymm)))
  · refine .orE (eq_or_ne i (succ k)) ?_ ?_
    · have hi : (i ≐ succ k) :: neg (i ≐ k) :: Γ ⊢[PRAAx] i ≐ succ k := Prf.hyp0
      exact (lower_congr (.eqRefl k) ((tau_congr (.eqRefl k) hi).eqTrans (tau_right k))).eqTrans
        ((lower_other k k below.wk.wk).eqTrans ((lower_at k).eqSymm.eqTrans (lower_congr (.eqRefl k) hi.eqSymm)))
    · exact lower_congr (.eqRefl k) (tau_other k i Prf.hyp1 Prf.hyp0)

/-! ## The two address sums -/

/-- The power of the radix at the label of the row `R[w_i]` and the column ordinal `j`. -/
def labelPower (R b m w i j : PTm n) : PTm n := pw b (pairT (entry R (digit m w i)) j)

ipra_subst labelPower [pw, subst_ap2, subst_pairT, subst_entry, subst_digit]

theorem label_power_congr (R b m : PTm n) {w w' i i' j j' : PTm n} (hw : Γ ⊢[PRAAx] w ≐ w')
    (hi : Γ ⊢[PRAAx] i ≐ i') (hj : Γ ⊢[PRAAx] j ≐ j') :
    Γ ⊢[PRAAx] labelPower R b m w i j ≐ labelPower R b m w' i' j' := by
  ipra_congr (labelPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl R, .eqRefl b, .eqRefl m, hw, hi, hj] using [subst_labelPower]

/-- The data of the address sums: the row list, the radix, the dimension, the word and the column
ordinal. -/
def wordData (R b m w k : PTm n) : PTm n := pairT R (pairT b (pairT m (pairT w k)))

ipra_subst wordData [subst_pairT]

/-- The summand of the address: `b ^ pairT R[w_i] i`. -/
def fullBody : PTm 2 :=
  labelPower (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (var 0) (var 0)

/-- The summand of the lowered address: `b ^ pairT R[w_i] (lower k i)`. -/
def lowBody : PTm 2 :=
  labelPower (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (var 0) (lower (sndT (sndT (sndT (sndT (var 1))))) (var 0))

theorem full_body_at (R b m w k i : PTm n) :
    Γ ⊢[PRAAx] inst2 fullBody i (wordData R b m w k) ≐ labelPower R b m w i i := by
  simp only [fullBody, wordData, inst2, subst_labelPower, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) R (pairT b (pairT m (pairT w k)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (labelPower (var 0) (var 1) (var 2) (var 3) (var 4) (var 4) : PTm 5)
    with [fst_pair R (pairT b (pairT m (pairT w k))), t1.fstE, t2.fstE, t3.fstE, .eqRefl i]
    using [subst_labelPower]

theorem low_body_at (R b m w k i : PTm n) :
    Γ ⊢[PRAAx] inst2 lowBody i (wordData R b m w k) ≐ labelPower R b m w i (lower k i) := by
  simp only [lowBody, wordData, inst2, subst_labelPower, subst_lower, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) R (pairT b (pairT m (pairT w k)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  ipra_congr (labelPower (var 0) (var 1) (var 2) (var 3) (var 5) (lower (var 4) (var 5)) : PTm 6)
    with [fst_pair R (pairT b (pairT m (pairT w k))), t1.fstE, t2.fstE, t3.fstE, t3.sndE, .eqRefl i]
    using [subst_labelPower, subst_lower]

/-- The address of the word with the column `k + 1` lowered to `k`. -/
def lowAddress (R b m w k : PTm n) : PTm n := ap2 (sumF lowBody) m (wordData R b m w k)

ipra_subst lowAddress [subst_ap2, subst_wordData]

theorem low_address_congr (R b m k : PTm n) {w w' : PTm n} (hw : Γ ⊢[PRAAx] w ≐ w') :
    Γ ⊢[PRAAx] lowAddress R b m w k ≐ lowAddress R b m w' k := by
  ipra_congr (lowAddress (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl R, .eqRefl b, .eqRefl m, hw, .eqRefl k] using [subst_lowAddress]

/-- The address of a word of a paired label matrix is the sum of the powers of its labels. -/
theorem address_as_full (E R b m w k : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) :
    Γ ⊢[PRAAx] termAddress E b m w m ≐ ap2 (sumF fullBody) m (wordData R b m w k) := by
  refine (term_address_as_label_power_sum E b m w m).eqTrans
    (label_power_sum_congr fullBody (wordData R b m w k) (selectedLabelWord E m w m) b m ?_).eqSymm
  ipra_enter [hi] with [paired] using [subst_pairedPrefix, subst_wordData, subst_selectedLabelWord, pw,
    subst_ap2, subst_entry]
  exact (full_body_at _ _ _ _ _ (var 0)).eqTrans
    (congrPw (.eqRefl _) ((selected_label_at _ _ _ _ (var 0) hi).eqTrans
      (paired_prefix_at _ _ _ _ (var 0) paired (digit_bound _ _ _ hi) hi)).eqSymm)

private theorem bodies_agree (R b m w k : PTm n) :
    Γ ⊢[PRAAx] agreeExcept fullBody lowBody (wordData R b m w k) (wordData R b m w k) m (succ k) := by
  unfold agreeExcept
  ipra_enter [hi, hne] using [subst_wordData, ConciseIPRA.PTm.subst_succ]
  exact (full_body_at _ _ _ _ _ (var 0)).eqTrans
    ((label_power_congr _ _ _ (.eqRefl _) (.eqRefl _) (lower_other _ (var 0) hne).eqSymm).eqTrans
      (low_body_at _ _ _ _ _ (var 0)).eqSymm)

/-- For `k + 1 < m`, lowering the column `k + 1` replaces the power of the label
`pairT R[w_{k+1}] (k + 1)` in the address by the power of the label `pairT R[w_{k+1}] k`. -/
theorem address_low (E R b m w k : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] termAddress E b m w m + pw b (pairT (entry R (digit m w (succ k))) k) ≐
      lowAddress R b m w k + pw b (pairT (entry R (digit m w (succ k))) (succ k)) := by
  have change := sum_single_change fullBody lowBody (wordData R b m w k) (wordData R b m w k) m (succ k) hk
    (bodies_agree R b m w k)
  have lowTerm : Γ ⊢[PRAAx] inst2 lowBody (succ k) (wordData R b m w k) ≐
      pw b (pairT (entry R (digit m w (succ k))) k) :=
    (low_body_at R b m w k (succ k)).eqTrans
      (label_power_congr R b m (.eqRefl w) (.eqRefl (succ k)) (lower_at k))
  exact (congrAdd (address_as_full E R b m w k paired) lowTerm.eqSymm).eqTrans
    (change.eqTrans (congrAdd (.eqRefl _) (full_body_at R b m w k (succ k))))

/-- For `k + 1 < m` the lowered address is unchanged if the positions `k` and `k + 1` of the word
are exchanged. -/
theorem low_swap (R b m w k : PTm n) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] lowAddress R b m (swapWord m w k) k ≐ lowAddress R b m w k := by
  have terms : Γ ⊢[PRAAx] ap2 (sumF lowBody) m (wordData R b m (swapWord m w k) k) ≐
      ap2 (sumF (sumSwapBody lowBody)) m (pairT k (wordData R b m w k)) := by
    apply sum_congr_bounded
    ipra_enter [hi] with [hk] using [subst_wordData, subst_pairT, subst_swapWord, ConciseIPRA.PTm.subst_succ]
    have moved : lt (var 0) (Syn.shift m) :: Γ.map Fm.shift ⊢[PRAAx]
        labelPower (Syn.shift R) (Syn.shift b) (Syn.shift m) (swapWord (Syn.shift m) (Syn.shift w) (Syn.shift k))
            (var 0) (lower (Syn.shift k) (var 0)) ≐
          labelPower (Syn.shift R) (Syn.shift b) (Syn.shift m) (Syn.shift w) (tau (Syn.shift k) (var 0))
            (lower (Syn.shift k) (tau (Syn.shift k) (var 0))) := by
      unfold labelPower
      exact congrPw (.eqRefl _)
        (congrPairT (entry_congr (.eqRefl _) (swapped_digit _ _ _ (var 0) hk hi)) (lower_tau _ (var 0)).eqSymm)
    exact (low_body_at _ _ _ _ _ (var 0)).eqTrans
      (moved.eqTrans ((sum_swap_body_at lowBody _ (var 0) _).eqTrans (low_body_at _ _ _ _ _ _)).eqSymm)
  exact terms.eqTrans (adjacent_sum lowBody m k (wordData R b m w k) hk)

/-! ## The shift of the column-raising derivation and the lowered address -/

/-- At a positive radix the power of the label `pairT a k` is at most the power of the label
`pairT a (k + 1)`. -/
theorem label_powers_ordered (b a k : PTm n) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b)) :
    Γ ⊢[PRAAx] le (pw b (pairT a k)) (pw b (pairT a (succ k))) :=
  pw_le_pw_exp (le_congr (.eqRefl _) hb.eqSymm (Common.one_le_succ (pred b)))
    (pairT_mono (le_refl a) (le_succ_self k))

/-- For `k + 1 < m` at a positive radix: if the address of the word is `d` plus the shift of the row
`R[w_{k+1}]`, the lowered address is `d`. -/
theorem low_of_shifted (E R b m w k d : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hk : Γ ⊢[PRAAx] lt (succ k) m) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] termAddress E b m w m ≐
      d + monus (pw b (pairT (entry R (digit m w (succ k))) (succ k)))
        (pw b (pairT (entry R (digit m w (succ k))) k))) :
    Γ ⊢[PRAAx] lowAddress R b m w k ≐ d := by
  have core := address_low E R b m w k paired hk
  have split := eq_add_of_le (label_powers_ordered b (entry R (digit m w (succ k))) k hb)
  refine add_right_cancel (c := pw b (pairT (entry R (digit m w (succ k))) (succ k))) ?_
  ipra_lc -natEq core + natEq h - natEq split

/-- For `k + 1 < m` at a positive radix: if the lowered address is `d`, the address of the word is
`d` plus the shift of the row `R[w_{k+1}]`. -/
theorem shifted_of_low (E R b m w k d : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hk : Γ ⊢[PRAAx] lt (succ k) m) (hb : Γ ⊢[PRAAx] b ≐ succ (pred b))
    (h : Γ ⊢[PRAAx] lowAddress R b m w k ≐ d) :
    Γ ⊢[PRAAx] termAddress E b m w m ≐
      d + monus (pw b (pairT (entry R (digit m w (succ k))) (succ k)))
        (pw b (pairT (entry R (digit m w (succ k))) k)) := by
  have core := address_low E R b m w k paired hk
  have split := eq_add_of_le (label_powers_ordered b (entry R (digit m w (succ k))) k hb)
  refine add_right_cancel (c := pw b (pairT (entry R (digit m w (succ k))) k)) ?_
  ipra_lc natEq core + natEq h + natEq split

/-! ## The digits of the address at the labels of the column `k + 1` -/

/-- Every one of the first `m` rows of the row list `R` is below `q`. -/
def rowsBelow (R m q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ lt (entry (Syn.shift R) (var 0)) (Syn.shift q))

ipra_subst rowsBelow [subst_up_shift', subst_lt, subst_entry]

theorem rows_below_at (R m q r : PTm n) (h : Γ ⊢[PRAAx] rowsBelow R m q) (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (entry R r) q := by
  ipra_elim h at r with [hr] using [rowsBelow]

/-- A bound on the labels `pairT a j` with `a ≤ q` and `j ≤ m + (k + 1)`. -/
def labelBound (q m k : PTm n) : PTm n := succ (pairT q (m + succ k))

ipra_subst labelBound [ConciseIPRA.PTm.subst_succ, subst_pairT, PTm.subst_add]

private theorem selected_paired (E R m w i : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (selectedLabelWord E m w m) i ≐ pairT (entry R (digit m w i)) i :=
  (selected_label_at E m w m i hi).eqTrans (paired_prefix_at E R m _ i paired (digit_bound m w i hi) hi)

private theorem word_labels_range (E R m w k q : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) :
    Γ ⊢[PRAAx] labelRange (selectedLabelWord E m w m) m (labelBound q m k) := by
  unfold labelRange
  ipra_enter [hi] with [paired, rows] using [subst_pairedPrefix, subst_rowsBelow, subst_selectedLabelWord,
    subst_labelBound]
  exact lt_congr (selected_paired _ _ _ _ (var 0) paired hi).eqSymm (.eqRefl _)
    (Order.lt_succ_of_le (pairT_mono (le_of_lt (rows_below_at _ _ _ _ rows (digit_bound _ _ _ hi)))
      (le_trans (le_of_lt hi) (le_add_right _ _))))

private theorem target_label_range (q m k a : PTm n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] lt (pairT a (succ k)) (labelBound q m k) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt ha) (le_add_left (succ k) m))

private theorem word_labels_layout (E R m w : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      sndT (entry (Syn.shift (selectedLabelWord E m w m)) (var 0)) ≐ var 0) := by
  ipra_enter [hi] with [paired] using [subst_pairedPrefix, subst_selectedLabelWord]
  exact (congrSnd (selected_paired _ _ _ _ (var 0) paired hi)).eqTrans (snd_pair _ _)

private theorem eqb_pair_left (x y c : PTm n) : Γ ⊢[PRAAx] eqb (pairT x c) (pairT y c) ≐ eqb x y := by
  refine .orE (eq_or_ne x y) ?_ ?_
  · exact (eqb_of_eq (congrPairT Prf.hyp0 (.eqRefl c))).eqTrans (eqb_of_eq Prf.hyp0).eqSymm
  · exact (eqb_of_ne (.impI (.impE Prf.hyp1
      (LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap.pair_first Prf.hyp0)))).eqTrans
      (eqb_of_ne Prf.hyp0).eqSymm

/-- At the radix `succ T` with `m ≤ T`, for `k + 1 < m` and rows below `q`: the digit of the address
of a word at the label `pairT a (k + 1)`, `a < q`, is the bit `eqb R[w_{k+1}] a`. -/
theorem address_digit (E R T m w k q a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hm : Γ ⊢[PRAAx] le m T) (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q)
    (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a (succ k)) (termAddress E (succ T) m w m) ≐
      eqb (entry R (digit m w (succ k))) a := by
  have hl := target_label_range q m k a ha
  exact (term_address_digit E T m w m (labelBound q m k) (pairT a (succ k))
      (word_labels_range E R m w k q paired rows) hm hl).eqTrans
    ((label_count_at_column (selectedLabelWord E m w m) (succ T) m (labelBound q m k) (pairT a (succ k)) (succ k)
        hl hk (snd_pair a (succ k)) (word_labels_layout E R m w paired)).eqTrans
      ((Common.congrEqb (selected_paired E R m w (succ k) paired hk) (.eqRefl _)).eqTrans
        (eqb_pair_left _ a (succ k))))

open private countLabel count_term_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingKronecker

private theorem absent_term (E R m w k a i : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hmk : Γ ⊢[PRAAx] le m (succ k)) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] eqb (entry (selectedLabelWord E m w m) i) (pairT a (succ k)) ≐ zero := by
  refine eqb_of_ne (.impI ?_)
  have same : (entry (selectedLabelWord E m w m) i ≐ pairT a (succ k)) :: Γ ⊢[PRAAx] i ≐ succ k :=
    LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap.pair_second
      ((selected_paired E R m w i paired.wk hi.wk).eqSymm.eqTrans Prf.hyp0)
  exact .impE (Common.ne_of_lt (lt_of_lt_of_le hi hmk)).wk same

/-- At the radix `succ T` with `m ≤ T`, for `m ≤ k + 1` and rows below `q`: the digit of the address
of a word at the label `pairT a (k + 1)`, `a < q`, is zero. -/
theorem address_digit_absent (E R T m w k q a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hm : Γ ⊢[PRAAx] le m T) (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q)
    (hmk : Γ ⊢[PRAAx] le m (succ k)) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a (succ k)) (termAddress E (succ T) m w m) ≐ zero := by
  have hl := target_label_range q m k a ha
  refine (term_address_digit E T m w m (labelBound q m k) (pairT a (succ k))
      (word_labels_range E R m w k q paired rows) hm hl).eqTrans
    ((label_count_at (selectedLabelWord E m w m) (succ T) m (labelBound q m k) (pairT a (succ k)) hl).eqTrans
      (sum_zero_of_bounded _ _ _ ?_))
  ipra_enter [hi] with [paired, hmk] using [subst_pairedPrefix, subst_selectedLabelWord, subst_pairT,
    ConciseIPRA.PTm.subst_succ]
  exact (count_term_at _ _ _ (var 0)).eqTrans (absent_term _ _ _ _ _ _ (var 0) paired hmk hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiLowAddress
