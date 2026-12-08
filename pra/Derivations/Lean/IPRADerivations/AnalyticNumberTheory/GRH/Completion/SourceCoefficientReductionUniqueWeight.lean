import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueDigits

/-!
# The weight of a degree, and the weight of the degrees of one minor

For a radix `b`, a list `Rc` of row colours, a colour `τ`, a column ordinal `k` and a row count `q`,

    colourDigits b Rc τ k q e = Σ_{a < q} eqb Rc[a] τ · dg b (pairT a k) e

is the multiplicity, in the monomial of the degree `e`, of the variables `x_{a,k}` of the rows of the
colour `τ`. For a filling `F` with column colours `κs`,

    weightPrefix F κs τ k d = Σ_{j < d} eqb κs[j] τ · sg (sndT F[j] - k)

is the number of the first `d` columns of the colour `τ` whose height exceeds `k`: the weight
`λ(τ, k)` of `SourceCoefficientReductionSemiEuler`.

Proved, for arbitrary terms in an arbitrary context:

* `colour_digits_congr`, `colour_digits_zero`: the multiplicity respects equality of the degree and
  is zero at the degree zero;
* `colour_digits_add`: if for every row `a < q` the digit of `e` at the label `pairT a k` is the sum
  of the digits of `i` and `j` (`digitsSplit b k q e i j`), the multiplicity of `e` is the sum of the
  multiplicities of `i` and `j`;
* `word_digits`: for a label matrix `E` that pairs the row list `R` with the column ordinals on the
  block `m`, with rows below `q` of the colour `κ`, at the radix `succ T` with `m ≤ T`, the
  multiplicity of the address of every word is `eqb κ τ · sg (m - k)`;
* `minor_weight`: the same for every degree with a nonzero coefficient in the minor of `E`;
* `weight_prefix_zero`, `weight_prefix_succ`: the recurrence of `weightPrefix`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeight

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open LeanProofs.IPRA.Signum (sg)
open SourceCoefficientReductionPivotColumnRaw (rawCoefficient raw_support)
open SourceCoefficientReductionSemiEuler (digit_congr leftData rightData left_data_at right_data_at)
open SourceCoefficientReductionSemiLowAddress (rowsBelow subst_rowsBelow rows_below_at)
open SourceCoefficientReductionSemiMinor (colourRows colour_rows_at rows_below_of_colour)
open SourceCoefficientReductionUniqueDigits (address_digit_at address_digit_absent_at)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The multiplicity of the variables of one colour and one column -/

/-- The summand of the row `a`: the bit that the row has the colour `τ`, times the digit of the
degree `e` at the label `pairT a k`. -/
def digitTerm (b Rc τ k e a : PTm n) : PTm n := eqb (entry Rc a) τ * dg b (pairT a k) e

ipra_subst digitTerm [PTm.subst_mul, subst_eqb, subst_entry, dg, pw, subst_ap2, subst_pairT]

theorem digit_term_congr {b b' Rc Rc' τ τ' k k' e e' a a' : PTm n} (hb : Γ ⊢[PRAAx] b ≐ b')
    (hR : Γ ⊢[PRAAx] Rc ≐ Rc') (hτ : Γ ⊢[PRAAx] τ ≐ τ') (hk : Γ ⊢[PRAAx] k ≐ k') (he : Γ ⊢[PRAAx] e ≐ e')
    (ha : Γ ⊢[PRAAx] a ≐ a') : Γ ⊢[PRAAx] digitTerm b Rc τ k e a ≐ digitTerm b' Rc' τ' k' e' a' := by
  ipra_congr (digitTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hb, hR, hτ, hk, he, ha] using [subst_digitTerm]

/-- The data of the sum: the radix, the row colours, the colour, the column ordinal, the degree. -/
def digitData (b Rc τ k e : PTm n) : PTm n := pairT b (pairT Rc (pairT τ (pairT k e)))

ipra_subst digitData [subst_pairT]

/-- The summand program. -/
def digitBody : PTm 2 :=
  digitTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (sndT (sndT (sndT (sndT (var 1))))) (var 0)

theorem digit_body_at (b Rc τ k e a : PTm n) :
    Γ ⊢[PRAAx] inst2 digitBody a (digitData b Rc τ k e) ≐ digitTerm b Rc τ k e a := by
  simp only [digitBody, digitData, inst2, subst_digitTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) b (pairT Rc (pairT τ (pairT k e)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  exact digit_term_congr (fst_pair b (pairT Rc (pairT τ (pairT k e)))) t1.fstE t2.fstE t3.fstE t3.sndE
    (.eqRefl a)

/-- The multiplicity of the variables `x_{a,k}`, `a < q`, of the rows of the colour `τ` in the
monomial of the degree `e`, at the radix `b`. -/
def colourDigits (b Rc τ k q e : PTm n) : PTm n := ap2 (sumF digitBody) q (digitData b Rc τ k e)

ipra_subst colourDigits [subst_ap2, subst_digitData]

theorem colour_digits_congr (b Rc τ k q : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ colourDigits b Rc τ k q e' := by
  ipra_congr (colourDigits (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [.eqRefl b, .eqRefl Rc, .eqRefl τ, .eqRefl k, .eqRefl q, h] using [subst_colourDigits]

/-- The degree zero has no variables. -/
theorem colour_digits_zero (b Rc τ k q : PTm n) : Γ ⊢[PRAAx] colourDigits b Rc τ k q zero ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [ha] using [subst_digitData, ConciseIPRA.PTm.subst_zero]
  exact (digit_body_at _ _ _ _ _ (var 0)).eqTrans
    ((congrMul (.eqRefl _)
      ((congrAp2 remF (quo_zero (pw _ _)) (.eqRefl _)).eqTrans (rem_zero _))).eqTrans (mul_zero _))

/-! ## Additivity -/

/-- For every row `a < q` the digit of `e` at the label `pairT a k` is the sum of the digits of `i`
and of `j`. -/
def digitsSplit (b k q e i j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    dg (Syn.shift b) (pairT (var 0) (Syn.shift k)) (Syn.shift e) ≐
      dg (Syn.shift b) (pairT (var 0) (Syn.shift k)) (Syn.shift i) +
        dg (Syn.shift b) (pairT (var 0) (Syn.shift k)) (Syn.shift j))

ipra_subst digitsSplit [subst_up_shift', subst_lt, PTm.subst_add, dg, pw, subst_ap2, subst_pairT]

theorem digits_split_at (b k q e i j a : PTm n) (h : Γ ⊢[PRAAx] digitsSplit b k q e i j)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] dg b (pairT a k) e ≐ dg b (pairT a k) i + dg b (pairT a k) j := by
  ipra_elim h at a with [ha] using [digitsSplit, PTm.subst_add, dg, pw, subst_ap2, subst_pairT]

private theorem term_add (b Rc τ k e i j a : PTm n)
    (h : Γ ⊢[PRAAx] dg b (pairT a k) e ≐ dg b (pairT a k) i + dg b (pairT a k) j) :
    Γ ⊢[PRAAx] digitTerm b Rc τ k e a ≐ digitTerm b Rc τ k i a + digitTerm b Rc τ k j a :=
  (congrMul (.eqRefl (eqb (entry Rc a) τ)) h).eqTrans (mul_add _ _ _)

private theorem pair_term (b Rc τ k q e i j a : PTm n) (h : Γ ⊢[PRAAx] digitsSplit b k q e i j)
    (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] inst2 digitBody a (digitData b Rc τ k e) ≐
      inst2 (addBody (leftData digitBody) (rightData digitBody)) a
        (pairT (digitData b Rc τ k i) (digitData b Rc τ k j)) := by
  rw [inst2_addBody]
  exact (digit_body_at b Rc τ k e a).eqTrans
    ((term_add b Rc τ k e i j a (digits_split_at b k q e i j a h ha)).eqTrans
      (congrAdd ((left_data_at digitBody _ _ a).eqTrans (digit_body_at b Rc τ k i a)).eqSymm
        ((right_data_at digitBody _ _ a).eqTrans (digit_body_at b Rc τ k j a)).eqSymm))

/-- If the digits at the labels of the column `k` split, the multiplicities add. -/
theorem colour_digits_add (b Rc τ k q e i j : PTm n) (h : Γ ⊢[PRAAx] digitsSplit b k q e i j) :
    Γ ⊢[PRAAx] colourDigits b Rc τ k q e ≐ colourDigits b Rc τ k q i + colourDigits b Rc τ k q j := by
  have whole : Γ ⊢[PRAAx] ap2 (sumF digitBody) q (digitData b Rc τ k e) ≐
      ap2 (sumF (addBody (leftData digitBody) (rightData digitBody))) q
        (pairT (digitData b Rc τ k i) (digitData b Rc τ k j)) := by
    apply sum_congr_bounded
    ipra_enter [ha] with [h] using [subst_digitsSplit, subst_digitData, subst_pairT]
    exact pair_term _ _ _ _ _ _ _ _ (var 0) h ha
  have left : Γ ⊢[PRAAx] ap2 (sumF (leftData digitBody)) q
      (pairT (digitData b Rc τ k i) (digitData b Rc τ k j)) ≐ ap2 (sumF digitBody) q (digitData b Rc τ k i) := by
    apply sum_congr_bounded
    ipra_enter [ha] using [subst_digitData, subst_pairT]
    exact left_data_at digitBody _ _ (var 0)
  have right : Γ ⊢[PRAAx] ap2 (sumF (rightData digitBody)) q
      (pairT (digitData b Rc τ k i) (digitData b Rc τ k j)) ≐ ap2 (sumF digitBody) q (digitData b Rc τ k j) := by
    apply sum_congr_bounded
    ipra_enter [ha] using [subst_digitData, subst_pairT]
    exact right_data_at digitBody _ _ (var 0)
  exact whole.eqTrans ((sum_add _ _ q _).eqTrans (congrAdd left right))

/-! ## The address of a word -/

/-- The bit that the row `a` has the colour `τ`, on the data `pairT Rc τ`. -/
def colourOf : PTm 2 := eqb (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem colour_of_at (Rc τ a : PTm n) : Γ ⊢[PRAAx] inst2 colourOf a (pairT Rc τ) ≐ eqb (entry Rc a) τ := by
  simp only [colourOf, inst2, subst_eqb, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Common.congrEqb (entry_congr (fst_pair Rc τ) (.eqRefl a)) (snd_pair Rc τ)

section Word

variable (E R T m w Rc τ κ k q : PTm n)

private theorem word_term (a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] inst2 digitBody a (digitData (succ T) Rc τ k (termAddress E (succ T) m w m)) ≐
      inst2 (dB colourOf) a (pairT (entry R (digit m w k)) (pairT Rc τ)) := by
  rw [inst2_dB]
  exact (digit_body_at _ _ _ _ _ a).eqTrans
    ((congrMul (.eqRefl (eqb (entry Rc a) τ)) (address_digit_at E R T m w k q a paired hm rows ha hk)).eqTrans
      ((mul_comm _ _).eqTrans
        (congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl a))
          ((congrInst2 colourOf (.eqRefl a) (snd_pair _ _)).eqTrans (colour_of_at Rc τ a)).eqSymm)))

/-- For `k < m` the multiplicity of the address of a word is the bit that the row of the word in the
column `k` has the colour `τ`. -/
theorem word_digits_present (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q (termAddress E (succ T) m w m) ≐
      eqb (entry Rc (entry R (digit m w k))) τ := by
  have terms : Γ ⊢[PRAAx] ap2 (sumF digitBody) q (digitData (succ T) Rc τ k (termAddress E (succ T) m w m)) ≐
      ap2 (sumF (dB colourOf)) q (pairT (entry R (digit m w k)) (pairT Rc τ)) := by
    apply sum_congr_bounded
    ipra_enter [ha] with [paired, hm, rows, hk] using [subst_pairedPrefix, subst_rowsBelow, subst_le, subst_lt,
      subst_digitData, subst_pairT, subst_termAddress, subst_entry, subst_digit, ConciseIPRA.PTm.subst_succ]
    exact word_term _ _ _ _ _ _ _ _ _ (var 0) paired hm rows ha hk
  exact terms.eqTrans
    ((LeanProofs.IPRA.sum_delta colourOf (rows_below_at R m q _ rows (digit_bound m w k hk))).eqTrans
      (colour_of_at Rc τ _))

/-- For `m ≤ k` the multiplicity of the address of a word is zero. -/
theorem word_digits_absent (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q (termAddress E (succ T) m w m) ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [ha] with [paired, hm, rows, hmk] using [subst_pairedPrefix, subst_rowsBelow, subst_le,
    subst_digitData, subst_termAddress, ConciseIPRA.PTm.subst_succ]
  exact (digit_body_at _ _ _ _ _ (var 0)).eqTrans
    ((congrMul (.eqRefl _) (address_digit_absent_at _ _ _ _ _ _ _ (var 0) paired hm rows ha hmk)).eqTrans
      (mul_zero _))

/-- The multiplicity of the address of a word of a label matrix whose rows are below `q` and have
the colour `κ`: one if `κ = τ` and the column `k` is in the block, zero otherwise. -/
theorem word_digits (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q (termAddress E (succ T) m w m) ≐ eqb κ τ * sg (monus m k) := by
  have below := rows_below_of_colour R Rc κ m q rows
  refine .orE (lt_or_le k m) ?_ ?_
  · have hk : lt k m :: Γ ⊢[PRAAx] lt k m := Prf.hyp0
    have colour := (colour_rows_at R Rc κ m q _ rows.wk (digit_bound m w k hk)).andE₂
    exact (word_digits_present E R T m w Rc τ k q paired.wk hm.wk below.wk hk).eqTrans
      ((Common.congrEqb colour (.eqRefl τ)).eqTrans
        ((Common.mul_one_right' _).eqTrans
          (congrMul (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Totatives.sg_lt hk).eqSymm)))
  · have hmk : le m k :: Γ ⊢[PRAAx] le m k := Prf.hyp0
    exact (word_digits_absent E R T m w Rc τ k q paired.wk hm.wk below.wk hmk).eqTrans
      ((mul_zero (eqb κ τ)).eqSymm.eqTrans
        (congrMul (.eqRefl _) (LeanProofs.IPRA.AnalyticNumberTheory.Totatives.sg_le hmk).eqSymm))

/-- The multiplicity of a degree with a nonzero coefficient in the minor. -/
theorem minor_weight (x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x ≐ qzero)) :
    Γ ⊢[PRAAx] colourDigits (succ T) Rc τ k q x ≐ eqb κ τ * sg (monus m k) :=
  (colour_digits_congr (succ T) Rc τ k q (raw_support E (succ T) m x support).andE₂.andE₂.eqSymm).eqTrans
    (word_digits E R T m _ Rc τ κ k q paired hm rows)

end Word

/-! ## The weight of a prefix of the columns -/

/-- The summand of the column `j`: the bit that the column has the colour `τ`, times the bit that
its height exceeds `k`. -/
def weightTerm (F κs τ k j : PTm n) : PTm n := eqb (entry κs j) τ * sg (monus (sndT (entry F j)) k)

ipra_subst weightTerm [PTm.subst_mul, subst_eqb, subst_entry, PTm.subst_monus, subst_sndT,
  ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

/-- The data of the weight: the filling, the column colours, the colour, the column ordinal. -/
def weightData (F κs τ k : PTm n) : PTm n := pairT F (pairT κs (pairT τ k))

ipra_subst weightData [subst_pairT]

/-- The summand program of the weight. -/
def weightBody : PTm 2 :=
  weightTerm (fstT (var 1)) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1)))) (sndT (sndT (sndT (var 1))))
    (var 0)

theorem weight_body_at (F κs τ k j : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody j (weightData F κs τ k) ≐ weightTerm F κs τ k j := by
  simp only [weightBody, weightData, inst2, subst_weightTerm, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have t1 := snd_pair (Γ := Γ) F (pairT κs (pairT τ k))
  have t2 := t1.sndE
  ipra_congr (weightTerm (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [fst_pair F (pairT κs (pairT τ k)), t1.fstE, t2.fstE, t2.sndE, .eqRefl j] using [subst_weightTerm]

/-- The number of the first `d` columns of the filling `F` that have the colour `τ` and a height
above `k`. -/
def weightPrefix (F κs τ k d : PTm n) : PTm n := ap2 (sumF weightBody) d (weightData F κs τ k)

ipra_subst weightPrefix [subst_ap2, subst_weightData]

theorem weight_prefix_zero (F κs τ k : PTm n) : Γ ⊢[PRAAx] weightPrefix F κs τ k zero ≐ zero :=
  sum_zero _ _

theorem weight_prefix_succ (F κs τ k d : PTm n) :
    Γ ⊢[PRAAx] weightPrefix F κs τ k (succ d) ≐ weightPrefix F κs τ k d + weightTerm F κs τ k d :=
  (sum_succ' weightBody d (weightData F κs τ k)).eqTrans (congrAdd (.eqRefl _) (weight_body_at F κs τ k d))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueWeight
