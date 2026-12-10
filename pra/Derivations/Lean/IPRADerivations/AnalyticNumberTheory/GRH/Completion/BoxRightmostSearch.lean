import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostGap
import IPRADerivations.Core.CongruenceTactic

/-!
# The rightmost root inside a box

`R` is a list of Gaussian rationals, `y` a reference point, `H/S` a half-height. The entry `R_i`
is in the box if `|im (y − R_i)| ≤ H/S` (`inBox y (entry R i) H S`); the box is the horizontal
strip of half-height `H/S` about the height of `y`. In the reference proof the abscissa is the
largest real part of a pole (`Lib/Analytic/Landau.lean`, `IsPolar.landau`, lines 237–243: `a` is a
least upper bound, and there is no pole in `re s > a`); the finite list of a chart also contains
roots at other heights, which do not matter for a real path at the height of `y`.

`boxRightmost R K y H S` is the index of the largest real part among the entries `R_0, …, R_K`
that are in the box, by two bounded searches (`RationalArgmin.selected`):

* `boxAnchor R K y H S`: the first index `i ≤ K` with `R_i` in the box, if there is one (the
  search minimises `1 ∸ boxBit`); `boxFlag R K y H S` is the bit of "`R_anchor` is in the box",
  that is of "the box is not empty";
* `boxRaw R K y H S`: the search for the smallest key `−re R_(m i)`, where the masked index `m i`
  is `i` if `R_i` is in the box and the anchor otherwise;
* `boxRightmost R K y H S = m (boxRaw R K y H S)`.

Results:

* `box_rightmost_bound`: `boxRightmost R K y H S ≤ K`.
* `box_rightmost_in_box`: if some `R_i`, `i ≤ K`, is in the box, the selected entry is in the box.
* `box_rightmost_point`: if `R_i`, `i ≤ K`, is in the box, then
  `re R_i ≤ re R_(boxRightmost R K y H S)`.
* `box_flag_of_in_box`, `box_empty_of_flag`, `box_rightmost_of_flag`: the flag is one if some
  `R_i`, `i ≤ K`, is in the box; if the flag is zero no `R_i`, `i ≤ K`, is in the box; if the flag
  is one the selected entry is in the box.

No hypothesis remains: the theorems hold for arbitrary terms `R`, `K`, `y`, `H`, `S`. Nothing is
proved here about the distance of a point to the entries of the list (`BoxRightmostApart`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostSearch

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalArgmin (rationalLE rationalLE_congr selected subst_selected)
open GaussianRationalMetric (qsub subst_qsub)
open BoxRightmostGap (sizeWithin rational_eq_symm)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The box -/

/-- `|im (y − r)| ≤ H/S`: `r` is in the strip of half-height `H/S` about the height of `y`. -/
def inBox (y r H S : PTm n) : Fm PTm n := sizeWithin (sndT (qsub y r)) H S

/-- The bit of `inBox y r H S`. -/
def boxBit (y r H S : PTm n) : PTm n :=
  eqb (monus (S * zabs (numeratorOf (sndT (qsub y r)))) (H * denominatorOf (sndT (qsub y r)))) zero

ipra_subst inBox
ipra_subst boxBit [zabs, Probability.Variance.ad, ZT.subst, numeratorOf]

theorem bit_of_in_box (y r H S : PTm n) (h : Γ ⊢[PRAAx] inBox y r H S) :
    Γ ⊢[PRAAx] boxBit y r H S ≐ one := eqb_of_eq h

theorem in_box_of_bit (y r H S : PTm n) (h : Γ ⊢[PRAAx] boxBit y r H S ≐ one) :
    Γ ⊢[PRAAx] inBox y r H S := Common.eq_of_eqb h

/-- Membership in the box is decidable. -/
theorem in_box_or_not (y r H S : PTm n) :
    Γ ⊢[PRAAx] inBox y r H S ⋎ neg (inBox y r H S) := eq_or_ne _ zero

/-! ## The data of the two searches -/

/-- The list, the reference point and the half-height as one datum. -/
def boxData (R y H S : PTm n) : PTm n := pairT (pairT R y) (pairT H S)

/-- The entry `i` of the list of the datum `D`. -/
def dataEntry (D i : PTm n) : PTm n := entry (fstT (fstT D)) i

/-- The bit of "the entry `i` of the list of `D` is in the box of `D`". -/
def dataBit (D i : PTm n) : PTm n :=
  boxBit (sndT (fstT D)) (entry (fstT (fstT D)) i) (fstT (sndT D)) (sndT (sndT D))

/-- The masked index: `i` if the entry `i` is in the box, `j` otherwise. -/
def maskIndex (D j i : PTm n) : PTm n := dataBit D i * i + monus one (dataBit D i) * j

/-- The rational code `p/1` of a natural number `p`, as a pair. -/
def bitCode (p : PTm n) : PTm n := pairT (pairT p zero) zero

ipra_subst boxData
ipra_subst dataEntry
ipra_subst dataBit
ipra_subst maskIndex
ipra_subst bitCode

theorem data_entry (R y H S i : PTm n) :
    Γ ⊢[PRAAx] dataEntry (boxData R y H S) i ≐ entry R i := by
  ipra_congr (entry (var 0) (var 1) : PTm 2)
    with [(congrFst (fst_pair (pairT R y) (pairT H S))).eqTrans (fst_pair R y),
      .eqRefl (Γ := Γ) i] using [dataEntry, boxData]

theorem data_bit (R y H S i : PTm n) :
    Γ ⊢[PRAAx] dataBit (boxData R y H S) i ≐ boxBit y (entry R i) H S := by
  ipra_congr (boxBit (var 0) (entry (var 1) (var 2)) (var 3) (var 4) : PTm 5)
    with [(congrSnd (fst_pair (pairT R y) (pairT H S))).eqTrans (snd_pair R y),
      (congrFst (fst_pair (pairT R y) (pairT H S))).eqTrans (fst_pair R y),
      .eqRefl (Γ := Γ) i,
      (congrFst (snd_pair (pairT R y) (pairT H S))).eqTrans (fst_pair H S),
      (congrSnd (snd_pair (pairT R y) (pairT H S))).eqTrans (snd_pair H S)]
    using [dataBit, boxData]

theorem data_bit_congr (D : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] dataBit D i ≐ dataBit D j := by
  ipra_congr (dataBit (var 0) (var 1) : PTm 2) with [.eqRefl (Γ := Γ) D, h]

theorem data_entry_congr (D : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] dataEntry D i ≐ dataEntry D j := by
  ipra_congr (dataEntry (var 0) (var 1) : PTm 2) with [.eqRefl (Γ := Γ) D, h]

theorem data_bit_cases (D i : PTm n) :
    Γ ⊢[PRAAx] (dataBit D i ≐ zero) ⋎ (dataBit D i ≐ one) :=
  Common.eqb_zero_or_one _ _

theorem mask_in (D j i : PTm n) (h : Γ ⊢[PRAAx] dataBit D i ≐ one) :
    Γ ⊢[PRAAx] maskIndex D j i ≐ i :=
  (congrAdd (congrMul h (.eqRefl i))
    (congrMul ((congrMonus (.eqRefl one) h).eqTrans (monus_self one)) (.eqRefl j))).eqTrans
    (by ipra_ring)

theorem mask_out (D j i : PTm n) (h : Γ ⊢[PRAAx] dataBit D i ≐ zero) :
    Γ ⊢[PRAAx] maskIndex D j i ≐ j :=
  (congrAdd (congrMul h (.eqRefl i))
    (congrMul ((congrMonus (.eqRefl one) h).eqTrans (monus_zero one)) (.eqRefl j))).eqTrans
    (by ipra_ring)

theorem mask_bound (D j i K : PTm n) (hj : Γ ⊢[PRAAx] le j K) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] le (maskIndex D j i) K :=
  .orE (data_bit_cases D i)
    (le_congr (mask_out D j i Prf.hyp0).eqSymm (.eqRefl _) hj.wk)
    (le_congr (mask_in D j i Prf.hyp0).eqSymm (.eqRefl _) hi.wk)

/-! ## The first search: an entry in the box -/

/-- The comparison of two codes `p/1`, `q/1` is the comparison of `p` and `q`. -/
theorem bit_code_left (p q : PTm n) : Γ ⊢[PRAAx] RationalArgmin.left (bitCode p) (bitCode q) ≐ p := by
  show Γ ⊢[PRAAx] fstT (fstT (pairT (pairT p zero) zero)) * succ (sndT (pairT (pairT q zero) zero)) +
    sndT (fstT (pairT (pairT q zero) zero)) * succ (sndT (pairT (pairT p zero) zero)) ≐ p
  exact (congrAdd
    (congrMul ((congrFst (fst_pair (pairT p zero) zero)).eqTrans (fst_pair p zero))
      (congrSucc (snd_pair (pairT q zero) zero)))
    (congrMul ((congrSnd (fst_pair (pairT q zero) zero)).eqTrans (snd_pair q zero))
      (congrSucc (snd_pair (pairT p zero) zero)))).eqTrans (by ipra_ring)

/-- The key of the first search: `1 ∸ boxBit` of the entry `var 0` of the datum `var 1`. -/
def flagF : PR 2 := PTm.toPR (bitCode (monus one (dataBit (var 1) (var 0))) : PTm 2)

theorem flag_at (D i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value flagF i D ≐ bitCode (monus one (dataBit D i)) := by
  simpa [RationalArgmin.value, flagF, ap2] using
    toPR_eq (Γ := Γ) (bitCode (monus one (dataBit (var 1) (var 0))) : PTm 2) ![i, D]

/-- The first search minimises `1 ∸ boxBit`. -/
theorem anchor_minimal (D K i : PTm n) (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] le (monus one (dataBit D (selected flagF K D))) (monus one (dataBit D i)) :=
  le_congr
    (bit_code_left (monus one (dataBit D (selected flagF K D))) (monus one (dataBit D i)))
    (bit_code_left (monus one (dataBit D i)) (monus one (dataBit D (selected flagF K D))))
    (rationalLE_congr (flag_at D (selected flagF K D)) (flag_at D i)
      (RationalArgmin.selected_minimal flagF K i D hi))

/-- If some entry `i ≤ K` is in the box, the entry found by the first search is in the box. -/
theorem anchor_in (D K i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hb : Γ ⊢[PRAAx] dataBit D i ≐ one) :
    Γ ⊢[PRAAx] dataBit D (selected flagF K D) ≐ one := by
  have low := anchor_minimal (Γ := Γ) D K i hi
  have z : Γ ⊢[PRAAx] monus one (dataBit D i) ≐ zero :=
    (congrMonus (.eqRefl one) hb).eqTrans (monus_self one)
  have e : Γ ⊢[PRAAx] monus one (dataBit D (selected flagF K D)) ≐ zero :=
    (monus_zero _).eqSymm.eqTrans (le_congr (.eqRefl _) z low)
  exact eqb_of_eq (Common.eq_of_eqb_compl_zero e)

/-! ## The second search: the largest real part in the box -/

/-- The key of the second search: `−re` of the entry with the masked index; the datum `var 1` is
the pair of the anchor and of the datum of the box. -/
def boxF : PR 2 := PTm.toPR (RationalArithmetic.negative
  (fstT (dataEntry (sndT (var 1)) (maskIndex (sndT (var 1)) (fstT (var 1)) (var 0)))) : PTm 2)

theorem box_key_raw (P i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value boxF i P ≐ RationalArithmetic.negative
      (fstT (dataEntry (sndT P) (maskIndex (sndT P) (fstT P) i))) := by
  simpa [RationalArgmin.value, boxF, ap2] using
    toPR_eq (Γ := Γ) (RationalArithmetic.negative
      (fstT (dataEntry (sndT (var 1)) (maskIndex (sndT (var 1)) (fstT (var 1)) (var 0)))) : PTm 2)
      ![i, P]

theorem box_key_at (D j i : PTm n) :
    Γ ⊢[PRAAx] RationalArgmin.value boxF i (pairT j D) ≐ RationalArithmetic.negative
      (fstT (dataEntry D (maskIndex D j i))) :=
  (box_key_raw (pairT j D) i).eqTrans (by
    ipra_congr (RationalArithmetic.negative
        (fstT (dataEntry (var 0) (maskIndex (var 0) (var 1) (var 2)))) : PTm 3)
      with [snd_pair j D, fst_pair j D, .eqRefl (Γ := Γ) i])

/-- `−Y ≤ −X` gives `X ≤ Y`. -/
theorem order_of_negatives (X Y : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (RationalArithmetic.negative Y) (RationalArithmetic.negative X)) :
    Γ ⊢[PRAAx] rationalLE X Y :=
  RationalArgmin.transitive
    (RationalArgmin.eq_le (rational_eq_symm (RationalArithmetic.recode_equal X)))
    (RationalArgmin.transitive
      (rationalLE_congr (RationalAlgebra.negative_involution _) (RationalAlgebra.negative_involution _)
        (RationalAlgebra.negative_antitone _ _ h))
      (RationalArgmin.eq_le (RationalArithmetic.recode_equal Y)))

/-- If some entry `i ≤ K` is in the box, the masked index of the second search is in the box. -/
theorem selected_in (D K i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hb : Γ ⊢[PRAAx] dataBit D i ≐ one) :
    Γ ⊢[PRAAx] dataBit D (maskIndex D (selected flagF K D)
      (selected boxF K (pairT (selected flagF K D) D))) ≐ one :=
  .orE (data_bit_cases D (selected boxF K (pairT (selected flagF K D) D)))
    ((data_bit_congr D (mask_out D (selected flagF K D) _ Prf.hyp0)).eqTrans
      (anchor_in D K i hi hb).wk)
    ((data_bit_congr D (mask_in D (selected flagF K D) _ Prf.hyp0)).eqTrans Prf.hyp0)

/-- Every entry `i ≤ K` in the box has real part at most that of the selected entry. -/
theorem selected_point (D K i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hb : Γ ⊢[PRAAx] dataBit D i ≐ one) :
    Γ ⊢[PRAAx] rationalLE (fstT (dataEntry D i))
      (fstT (dataEntry D (maskIndex D (selected flagF K D)
        (selected boxF K (pairT (selected flagF K D) D))))) :=
  order_of_negatives _ _
    (rationalLE_congr
      (box_key_at D (selected flagF K D) (selected boxF K (pairT (selected flagF K D) D)))
      ((box_key_at D (selected flagF K D) i).eqTrans (RationalAlgebra.negative_congr
        (congrFst (data_entry_congr D (mask_in D (selected flagF K D) i hb)))))
      (RationalArgmin.selected_minimal boxF K i (pairT (selected flagF K D) D) hi))

/-! ## The rightmost root in the box -/

/-- The first index `i ≤ K` with `R_i` in the box, if there is one. -/
def boxAnchor (R K y H S : PTm n) : PTm n := selected flagF K (boxData R y H S)

/-- The raw index of the second search. -/
def boxRaw (R K y H S : PTm n) : PTm n :=
  selected boxF K (pairT (boxAnchor R K y H S) (boxData R y H S))

/-- The index of the largest real part among the entries `R_0, …, R_K` in the box. -/
def boxRightmost (R K y H S : PTm n) : PTm n :=
  maskIndex (boxData R y H S) (boxAnchor R K y H S) (boxRaw R K y H S)

/-- The bit of "the box is not empty": the bit of "`R_anchor` is in the box". -/
def boxFlag (R K y H S : PTm n) : PTm n := boxBit y (entry R (boxAnchor R K y H S)) H S

ipra_subst boxAnchor
ipra_subst boxRaw
ipra_subst boxRightmost
ipra_subst boxFlag

/-- The search stays in the range. -/
theorem box_rightmost_bound (R K y H S : PTm n) : Γ ⊢[PRAAx] le (boxRightmost R K y H S) K :=
  mask_bound _ _ _ K (RationalArgmin.selected_spec flagF K _) (RationalArgmin.selected_spec boxF K _)

/-- **The selected entry is in the box**, if some entry `R_i`, `i ≤ K`, is. -/
theorem box_rightmost_in_box (R K y H S i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hbox : Γ ⊢[PRAAx] inBox y (entry R i) H S) :
    Γ ⊢[PRAAx] inBox y (entry R (boxRightmost R K y H S)) H S :=
  in_box_of_bit _ _ _ _ ((data_bit R y H S (boxRightmost R K y H S)).eqSymm.eqTrans
    (selected_in (boxData R y H S) K i hi
      ((data_bit R y H S i).eqTrans (bit_of_in_box _ _ _ _ hbox))))

/-- **The rightmost real part in the box**: `re R_i ≤ re R_(boxRightmost R K y H S)` for every
`i ≤ K` with `R_i` in the box. -/
theorem box_rightmost_point (R K y H S i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hbox : Γ ⊢[PRAAx] inBox y (entry R i) H S) :
    Γ ⊢[PRAAx] rationalLE (fstT (entry R i)) (fstT (entry R (boxRightmost R K y H S))) :=
  rationalLE_congr (congrFst (data_entry R y H S i))
    (congrFst (data_entry R y H S (boxRightmost R K y H S)))
    (selected_point (boxData R y H S) K i hi
      ((data_bit R y H S i).eqTrans (bit_of_in_box _ _ _ _ hbox)))

/-- The flag is one if some entry `R_i`, `i ≤ K`, is in the box. -/
theorem box_flag_of_in_box (R K y H S i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hbox : Γ ⊢[PRAAx] inBox y (entry R i) H S) :
    Γ ⊢[PRAAx] boxFlag R K y H S ≐ one :=
  (data_bit R y H S (boxAnchor R K y H S)).eqSymm.eqTrans
    (anchor_in (boxData R y H S) K i hi
      ((data_bit R y H S i).eqTrans (bit_of_in_box _ _ _ _ hbox)))

/-- If the flag is zero, no entry `R_i`, `i ≤ K`, is in the box. -/
theorem box_empty_of_flag (R K y H S i : PTm n) (hi : Γ ⊢[PRAAx] le i K)
    (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ zero) :
    Γ ⊢[PRAAx] neg (inBox y (entry R i) H S) :=
  .impI (succ_ne_zero' _
    ((box_flag_of_in_box R K y H S i hi.wk Prf.hyp0).eqSymm.eqTrans hflag.wk))

/-- If the flag is one, the selected entry is in the box. -/
theorem box_rightmost_of_flag (R K y H S : PTm n) (hflag : Γ ⊢[PRAAx] boxFlag R K y H S ≐ one) :
    Γ ⊢[PRAAx] inBox y (entry R (boxRightmost R K y H S)) H S :=
  box_rightmost_in_box R K y H S (boxAnchor R K y H S)
    (RationalArgmin.selected_spec flagF K _) (in_box_of_bit _ _ _ _ hflag)

#print axioms box_rightmost_bound
#print axioms box_rightmost_in_box
#print axioms box_rightmost_point
#print axioms box_empty_of_flag
#print axioms box_rightmost_of_flag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostSearch
