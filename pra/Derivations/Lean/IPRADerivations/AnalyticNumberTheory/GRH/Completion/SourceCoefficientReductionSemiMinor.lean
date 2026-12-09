import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiMinorCells
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalInvolutionCancel
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport

/-!
# The column-raising derivation kills the minor of a column whose rows have one colour

Let `E` be a label matrix that pairs a row list `R` with the column ordinals on the block `m`
(`pairedPrefix E R m`), let all the rows `R[r]`, `r < m`, be below `q` and have the colour `κ` in
the list `Rc` of row colours (`colourRows R Rc κ m q`), and let the radix be `succ T` with `m ≤ T`.
Then for every colour `τ` and every column ordinal `k` the column-raising derivation
`E^τ_k = Σ_{a < q, Rc[a] = τ} x_{a,k} ∂/∂x_{a,k+1}` kills the minor:

    rowVanishes (columnDerived C N (succ T) Rc τ k q) N,
    C = polynomialMinor E (succ T) m (horizon E (succ T) m),  N = m * horizon E (succ T) m

(`column_raising_kills_minor`), and the same with `C = columnMinor c (succ T)`,
`N = columnDegree c (succ T)` for a filling column `c` (`column_raising_kills_column`). The
statements are unconditional, for arbitrary terms in an arbitrary context.

The proof. The coefficient of degree `d` of the derivation applied to the minor is the double sum
of the cells of `SourceCoefficientReductionSemiMinorCells` over the rows `a < q` and the ranks `t`
of the retained words. For `m ≤ k + 1` every cell is zero, because no label of a word has the
column ordinal `k + 1`. For `k + 1 < m` the cell of `a` and `t` is `delta s a` times
`wordValue … t`, where `s = R[w_{k+1}]` is the row that the word `w` of rank `t` assigns to the
column `k + 1` (`cell_single`), and

    wordValue R b m τ κ k d t = sign(w) · [κ = τ] · [lowAddress R b m w k = d].

So the sum over the rows is `wordValue … t`. The exchange of the positions `k` and `k + 1` of a word
is an involution of the ranks that reverses the sign and fixes the lowered address, so the sum of
`wordValue` over the ranks is zero (`words_cancel`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiMinor

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul canonical qmul_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (qnegative)
open LeanProofs.IPRA.Analysis.GaussianRationalPowerAlgebra (qmul_commutative)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (delta subst_delta)
open LeanProofs.IPRA.Analysis.GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (termsEqual)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums
  (zeroTerms sum_zero_of_terms sum_delta_canonical negativeBody)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (boundedRange inverseLaw mappedBody)
open LeanProofs.IPRA.Analysis.GaussianInverseBinomialRows (negative_congr negative_product)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (signPoint subst_signPoint sign_canonical)
open LeanProofs.IPRA.Analysis.GaussianDeterminantSignTransport (retained_sign_flip)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound count subst_count)
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap
  (rankSwap subst_rankSwap retained_transport rank_involution)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open SourceCoefficientReductionSemiCancel (involution_cancel)
open SourceCoefficientReductionSemiColumn
  (rowVanishes columnDerived columnData subst_columnData colourBody labelBody)
open SourceCoefficientReductionSemiDerivation (raisingSum derivedRow subst_derivedRow derived_row_coefficient)
open SourceCoefficientReductionSemiEuler (digitScalar digit_scalar_congr)
open SourceCoefficientReductionSemiLowAddress
  (lowAddress subst_lowAddress low_address_congr low_swap low_of_shifted shifted_of_low address_digit
    address_digit_absent rowsBelow subst_rowsBelow)
open SourceCoefficientReductionSemiMinorCells
  (shiftAt subst_shiftAt wordCell cellData subst_cellData fields subst_fields field_at cellBody cell_body_at
    raising_sum_cells)
open SourceCoefficientReductionSignedScalar (signed subst_signed signed_congr_parts signed_zero signed_one
  signed_canonical)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingPolynomialMinor
  (polynomialMinor subst_polynomialMinor horizon subst_horizon termAddress signedTermAtDegree
    signed_term_at_matching_degree signed_term_at_other_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "shiftBody" => SourceCoefficientReductionSemiColumn.shiftBody
local notation "deltaBody" => GaussianRationalMatrixFiniteSums.deltaBody

/-! ## Rows of one colour -/

/-- Every one of the first `m` rows of the row list `R` is below `q` and has the colour `κ` in the
list `Rc` of row colours. -/
def colourRows (R Rc κ m q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (lt (entry (Syn.shift R) (var 0)) (Syn.shift q) ⋏
      entry (Syn.shift Rc) (entry (Syn.shift R) (var 0)) ≐ Syn.shift κ))

ipra_subst colourRows [subst_up_shift', subst_lt, subst_entry]

theorem colour_rows_at (R Rc κ m q r : PTm n) (h : Γ ⊢[PRAAx] colourRows R Rc κ m q)
    (hr : Γ ⊢[PRAAx] lt r m) :
    Γ ⊢[PRAAx] lt (entry R r) q ⋏ entry Rc (entry R r) ≐ κ := by
  ipra_elim h at r with [hr] using [colourRows]

theorem rows_below_of_colour (R Rc κ m q : PTm n) (h : Γ ⊢[PRAAx] colourRows R Rc κ m q) :
    Γ ⊢[PRAAx] rowsBelow R m q := by
  unfold rowsBelow
  ipra_enter [hr] with [h] using [subst_colourRows]
  exact (colour_rows_at _ _ _ _ _ (var 0) h hr).andE₁

/-! ## Products with a zero or unit factor -/

private theorem left_zero_of_digit (C G X : PTm n) (h : Γ ⊢[PRAAx] G ≐ qzero) :
    Γ ⊢[PRAAx] qmul C (qmul G X) ≐ qzero :=
  (qmul_congr (.eqRefl C) ((qmul_congr h (.eqRefl X)).eqTrans (qmul_zero_left X))).eqTrans (qmul_zero_right C)

private theorem left_zero_of_term (C G X : PTm n) (h : Γ ⊢[PRAAx] X ≐ qzero) :
    Γ ⊢[PRAAx] qmul C (qmul G X) ≐ qzero :=
  (qmul_congr (.eqRefl C) ((qmul_congr (.eqRefl G) h).eqTrans (qmul_zero_right G))).eqTrans (qmul_zero_right C)

private theorem right_zero_of_unit (D X : PTm n) (h : Γ ⊢[PRAAx] D ≐ qzero) : Γ ⊢[PRAAx] qmul D X ≐ qzero :=
  (qmul_congr h (.eqRefl X)).eqTrans (qmul_zero_left X)

private theorem one_left (X : PTm n) (hX : Γ ⊢[PRAAx] canonical X) : Γ ⊢[PRAAx] qmul qone X ≐ X :=
  (GaussianRationalFiniteProduct.raw_one_left X).eqTrans (GaussianTranslatedNonconstant.recode_eq X hX)

private theorem delta_congr {x x' y y' : PTm n} (hx : Γ ⊢[PRAAx] x ≐ x') (hy : Γ ⊢[PRAAx] y ≐ y') :
    Γ ⊢[PRAAx] delta x y ≐ delta x' y' := by
  ipra_congr (delta (var 0) (var 1) : PTm 2) with [hx, hy] using [subst_delta]

private theorem shift_at_congr (b k : PTm n) {a a' : PTm n} (h : Γ ⊢[PRAAx] a ≐ a') :
    Γ ⊢[PRAAx] shiftAt b a k ≐ shiftAt b a' k := by
  ipra_congr (shiftAt (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl b, h, .eqRefl k] using [subst_shiftAt]

/-! ## The value of a word -/

/-- The sign of the word of rank `t`, times the scalar of the bit `eqb κ τ`, times the indicator
that the lowered address of the word is the degree `d`. -/
def wordValue (R b m τ κ k d t : PTm n) : PTm n :=
  qmul (signPoint m (wordCode m t))
    (qmul (signed (eqb κ τ) zero) (delta (lowAddress R b m (wordCode m t) k) d))

ipra_subst wordValue [GaussianRationalHorner.subst_qmul, subst_signPoint, subst_wordCode, subst_signed, subst_eqb,
  subst_delta, subst_lowAddress, ConciseIPRA.PTm.subst_zero]

theorem word_value_congr {R R' b b' m m' τ τ' κ κ' k k' d d' t t' : PTm n}
    (hR : Γ ⊢[PRAAx] R ≐ R') (hb : Γ ⊢[PRAAx] b ≐ b') (hm : Γ ⊢[PRAAx] m ≐ m') (hτ : Γ ⊢[PRAAx] τ ≐ τ')
    (hκ : Γ ⊢[PRAAx] κ ≐ κ') (hk : Γ ⊢[PRAAx] k ≐ k') (hd : Γ ⊢[PRAAx] d ≐ d') (ht : Γ ⊢[PRAAx] t ≐ t') :
    Γ ⊢[PRAAx] wordValue R b m τ κ k d t ≐ wordValue R' b' m' τ' κ' k' d' t' := by
  ipra_congr (wordValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [hR, hb, hm, hτ, hκ, hk, hd, ht] using [subst_wordValue]

theorem word_value_canonical (R b m τ κ k d t : PTm n) : Γ ⊢[PRAAx] canonical (wordValue R b m τ κ k d t) :=
  qmul_canonical _ _

/-! ## One cell -/

/-- A cell whose word does not have the shifted degree as its address is zero. -/
private theorem cell_miss_address (E b m Rc τ k d a t : PTm n)
    (hne : Γ ⊢[PRAAx] neg (termAddress E b m (wordCode m t) m ≐ d + shiftAt b a k)) :
    Γ ⊢[PRAAx] wordCell E b m Rc τ k d a t ≐ qzero :=
  left_zero_of_term _ _ _ (signed_term_at_other_degree E b m t _ hne)

/-- If the address of the word is the shifted degree, the digit scalar of the cell is the scalar of
the digit of the address. -/
private theorem digit_scalar_address (E b m k d a t : PTm n)
    (h : Γ ⊢[PRAAx] termAddress E b m (wordCode m t) m ≐ d + shiftAt b a k) :
    Γ ⊢[PRAAx] digitScalar b (pairT a (succ k)) (d + shiftAt b a k) ≐
      digitScalar b (pairT a (succ k)) (termAddress E b m (wordCode m t) m) :=
  digit_scalar_congr b (pairT a (succ k)) h.eqSymm

section Minor

variable (E R T m Rc τ κ k q d a t : PTm n)

/-- For `m ≤ k + 1` every cell is zero. -/
theorem cell_absent (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hmk : Γ ⊢[PRAAx] le m (succ k)) :
    Γ ⊢[PRAAx] wordCell E (succ T) m Rc τ k d a t ≐ qzero := by
  refine .orE (eq_or_ne (termAddress E (succ T) m (wordCode m t) m) (d + shiftAt (succ T) a k)) ?_ ?_
  · refine left_zero_of_digit _ _ _ ((digit_scalar_address E (succ T) m k d a t Prf.hyp0).eqTrans ?_)
    exact (signed_congr_parts
      (address_digit_absent E R T m (wordCode m t) k q a paired.wk hm.wk rows.wk ha.wk hmk.wk)
      (.eqRefl zero)).eqTrans signed_zero
  · exact cell_miss_address E (succ T) m Rc τ k d a t Prf.hyp0

/-- The digit scalar of a cell whose word has the shifted degree as its address, for `k + 1 < m`:
the scalar of the bit that the word assigns the row `a` to the column `k + 1`. -/
private theorem digit_scalar_bit (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt (succ k) m)
    (h : Γ ⊢[PRAAx] termAddress E (succ T) m (wordCode m t) m ≐ d + shiftAt (succ T) a k) :
    Γ ⊢[PRAAx] digitScalar (succ T) (pairT a (succ k)) (d + shiftAt (succ T) a k) ≐
      signed (eqb (entry R (digit m (wordCode m t) (succ k))) a) zero :=
  (digit_scalar_address E (succ T) m k d a t h).eqTrans
    (signed_congr_parts (address_digit E R T m (wordCode m t) k q a paired hm rows ha hk) (.eqRefl zero))

private theorem radix_positive : Γ ⊢[PRAAx] succ T ≐ succ (pred (succ T)) := congrSucc (pred_succ T).eqSymm

/-- The cell of the row that the word assigns to the column `k + 1`, if the address of the word is
the shifted degree. -/
private theorem cell_hit (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt (succ k) m)
    (h : Γ ⊢[PRAAx] termAddress E (succ T) m (wordCode m t) m ≐ d + shiftAt (succ T) a k)
    (hs : Γ ⊢[PRAAx] entry R (digit m (wordCode m t) (succ k)) ≐ a) :
    Γ ⊢[PRAAx] wordCell E (succ T) m Rc τ k d a t ≐
      qmul (delta (entry R (digit m (wordCode m t) (succ k))) a) (wordValue R (succ T) m τ κ k d t) := by
  have colour := (colour_rows_at R Rc κ m q _ rows (digit_bound m (wordCode m t) (succ k) hk)).andE₂
  have scalar : Γ ⊢[PRAAx] signed (eqb (entry Rc a) τ) zero ≐ signed (eqb κ τ) zero :=
    signed_congr_parts (Common.congrEqb ((entry_congr (.eqRefl Rc) hs.eqSymm).eqTrans colour) (.eqRefl τ))
      (.eqRefl zero)
  have digitOne : Γ ⊢[PRAAx] digitScalar (succ T) (pairT a (succ k)) (d + shiftAt (succ T) a k) ≐ qone :=
    (digit_scalar_bit E R T m k q d a t paired hm (rows_below_of_colour R Rc κ m q rows) ha hk h).eqTrans
      ((signed_congr_parts (eqb_of_eq hs) (.eqRefl zero)).eqTrans signed_one)
  have low : Γ ⊢[PRAAx] lowAddress R (succ T) m (wordCode m t) k ≐ d :=
    low_of_shifted E R (succ T) m (wordCode m t) k d paired hk (radix_positive T)
      (h.eqTrans (congrAdd (.eqRefl d) (shift_at_congr (succ T) k hs.eqSymm)))
  have left : Γ ⊢[PRAAx] wordCell E (succ T) m Rc τ k d a t ≐
      qmul (signed (eqb κ τ) zero) (signPoint m (wordCode m t)) :=
    qmul_congr scalar ((qmul_congr digitOne (signed_term_at_matching_degree E (succ T) m t _ h)).eqTrans
      (one_left _ (sign_canonical m (wordCode m t))))
  have right : Γ ⊢[PRAAx]
      qmul (delta (entry R (digit m (wordCode m t) (succ k))) a) (wordValue R (succ T) m τ κ k d t) ≐
        qmul (signPoint m (wordCode m t)) (signed (eqb κ τ) zero) :=
    (qmul_congr (delta_equal _ _ hs)
      (qmul_congr (.eqRefl (signPoint m (wordCode m t)))
        ((qmul_congr (.eqRefl (signed (eqb κ τ) zero)) (delta_equal _ _ low)).eqTrans
          (GaussianReciprocalHorner.qmul_one_right _ (signed_canonical _ _))))).eqTrans
      (one_left _ (qmul_canonical _ _))
  exact left.eqTrans ((qmul_commutative _ _).eqTrans right.eqSymm)

/-- The value of a word times the indicator of a row is zero if the row is the one assigned to the
column `k + 1` and the address of the word is not the shifted degree. -/
private theorem value_miss_low (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hk : Γ ⊢[PRAAx] lt (succ k) m)
    (hne : Γ ⊢[PRAAx] neg (termAddress E (succ T) m (wordCode m t) m ≐ d + shiftAt (succ T) a k))
    (hs : Γ ⊢[PRAAx] entry R (digit m (wordCode m t) (succ k)) ≐ a) :
    Γ ⊢[PRAAx] qmul (delta (entry R (digit m (wordCode m t) (succ k))) a) (wordValue R (succ T) m τ κ k d t) ≐
      qzero := by
  have other : Γ ⊢[PRAAx] neg (lowAddress R (succ T) m (wordCode m t) k ≐ d) :=
    .impI (.impE hne.wk
      ((shifted_of_low E R (succ T) m (wordCode m t) k d paired.wk hk.wk (radix_positive T) Prf.hyp0).eqTrans
        (congrAdd (.eqRefl d) (shift_at_congr (succ T) k hs.wk))))
  have inner : Γ ⊢[PRAAx]
      qmul (signed (eqb κ τ) zero) (delta (lowAddress R (succ T) m (wordCode m t) k) d) ≐ qzero :=
    (qmul_congr (.eqRefl _) (delta_unequal _ _ other)).eqTrans (qmul_zero_right _)
  exact left_zero_of_term (delta (entry R (digit m (wordCode m t) (succ k))) a) (signPoint m (wordCode m t)) _ inner

/-- A cell of a row that the word does not assign to the column `k + 1` is zero, if the address of
the word is the shifted degree. -/
private theorem cell_miss_row (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt (succ k) m)
    (h : Γ ⊢[PRAAx] termAddress E (succ T) m (wordCode m t) m ≐ d + shiftAt (succ T) a k)
    (hs : Γ ⊢[PRAAx] neg (entry R (digit m (wordCode m t) (succ k)) ≐ a)) :
    Γ ⊢[PRAAx] wordCell E (succ T) m Rc τ k d a t ≐ qzero :=
  left_zero_of_digit _ _ _
    ((digit_scalar_bit E R T m k q d a t paired hm rows ha hk h).eqTrans
      ((signed_congr_parts (eqb_of_ne hs) (.eqRefl zero)).eqTrans signed_zero))

/-- For `k + 1 < m` the cell of the row `a < q` and the rank `t` is the value of the word of rank
`t` if the word assigns the row `a` to the column `k + 1`, and zero otherwise. -/
theorem cell_single (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] wordCell E (succ T) m Rc τ k d a t ≐
      qmul (delta (entry R (digit m (wordCode m t) (succ k))) a) (wordValue R (succ T) m τ κ k d t) := by
  refine .orE (eq_or_ne (termAddress E (succ T) m (wordCode m t) m) (d + shiftAt (succ T) a k)) ?_ ?_
  · refine .orE (eq_or_ne (entry R (digit m (wordCode m t) (succ k))) a) ?_ ?_
    · exact cell_hit E R T m Rc τ κ k q d a t paired.wk.wk hm.wk.wk rows.wk.wk ha.wk.wk hk.wk.wk Prf.hyp1
        Prf.hyp0
    · exact (cell_miss_row E R T m Rc τ k q d a t paired.wk.wk hm.wk.wk
          (rows_below_of_colour R Rc κ m q rows).wk.wk ha.wk.wk hk.wk.wk Prf.hyp1 Prf.hyp0).eqTrans
        (right_zero_of_unit _ _ (delta_unequal _ _ Prf.hyp0)).eqSymm
  · refine .orE (eq_or_ne (entry R (digit m (wordCode m t) (succ k))) a) ?_ ?_
    · exact (cell_miss_address E (succ T) m Rc τ k d a t Prf.hyp1).eqTrans
        (value_miss_low E R T m τ κ k d a t paired.wk.wk hk.wk.wk Prf.hyp1 Prf.hyp0).eqSymm
    · exact (cell_miss_address E (succ T) m Rc τ k d a t Prf.hyp1).eqTrans
        (right_zero_of_unit _ _ (delta_unequal _ _ Prf.hyp0)).eqSymm

/-! ## The programs of the word values and of the exchange of ranks -/

/-- The program of `wordValue` on the data of the cells. -/
def wordBody : PTm 2 :=
  wordValue (fields (var 1) 1) (fields (var 1) 2) (fields (var 1) 3) (fields (var 1) 5) (fields (var 1) 6)
    (fields (var 1) 7) (fields (var 1) 8) (var 0)

/-- The program of the exchange of the positions `k` and `k + 1` on the ranks of the retained
words. -/
def rankBody : PTm 2 := rankSwap (fields (var 1) 3) (fields (var 1) 7) (var 0)

/-- The program that returns its data. -/
def constBody : PTm 2 := var 1

theorem const_body_at (i x : PTm n) : inst2 constBody i x = x := by simp [constBody, inst2]

variable (b : PTm n)

theorem word_body_at :
    Γ ⊢[PRAAx] inst2 wordBody t (cellData E R b m Rc τ κ k d) ≐ wordValue R b m τ κ k d t := by
  simp only [wordBody, inst2, subst_wordValue, subst_fields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact word_value_congr (field_at E R b m Rc τ κ k d 1) (field_at E R b m Rc τ κ k d 2)
    (field_at E R b m Rc τ κ k d 3) (field_at E R b m Rc τ κ k d 5) (field_at E R b m Rc τ κ k d 6)
    (field_at E R b m Rc τ κ k d 7) (field_at E R b m Rc τ κ k d 8) (.eqRefl t)

private theorem rank_congr {m m' k k' t t' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m') (hk : Γ ⊢[PRAAx] k ≐ k')
    (ht : Γ ⊢[PRAAx] t ≐ t') : Γ ⊢[PRAAx] rankSwap m k t ≐ rankSwap m' k' t' := by
  ipra_congr (rankSwap (var 0) (var 1) (var 2) : PTm 3) with [hm, hk, ht] using [subst_rankSwap]

theorem rank_body_at : Γ ⊢[PRAAx] inst2 rankBody t (cellData E R b m Rc τ κ k d) ≐ rankSwap m k t := by
  simp only [rankBody, inst2, subst_rankSwap, subst_fields, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact rank_congr (field_at E R b m Rc τ κ k d 3) (field_at E R b m Rc τ κ k d 7) (.eqRefl t)

/-! ## The sum over the rows -/

private theorem column_term (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] inst3 cellBody a (fstT (pairT t (cellData E R (succ T) m Rc τ κ k d)))
        (sndT (pairT t (cellData E R (succ T) m Rc τ κ k d))) ≐
      inst2 (deltaBody constBody) a
        (pairT (entry R (digit m (wordCode m t) (succ k))) (wordValue R (succ T) m τ κ k d t)) := by
  rw [← GaussianRationalFubini.column_body_at]
  have read := GaussianRationalMatrixFiniteSums.delta_body_at (Γ := Γ) constBody
    (entry R (digit m (wordCode m t) (succ k))) a (wordValue R (succ T) m τ κ k d t)
  rw [const_body_at] at read
  exact (GaussianRationalFubini.column_entry cellBody a t _).eqTrans
    ((cell_body_at E R (succ T) m Rc τ κ k d a t).eqTrans
      ((cell_single E R T m Rc τ κ k q d a t paired hm rows ha hk).eqTrans read.eqSymm))

/-- For `k + 1 < m` the sum of the cells of the rank `t` over the rows below `q` is the value of the
word of rank `t`. -/
theorem column_value (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column cellBody t q (cellData E R (succ T) m Rc τ κ k d) ≐
      wordValue R (succ T) m τ κ k d t := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnBody cellBody) (deltaBody constBody) q
      (pairT t (cellData E R (succ T) m Rc τ κ k d))
      (pairT (entry R (digit m (wordCode m t) (succ k))) (wordValue R (succ T) m τ κ k d t)) := by
    unfold termsEqual
    ipra_enter [ha] with [paired, hm, rows, hk] using [subst_pairedPrefix, subst_colourRows, subst_le, subst_lt,
      subst_pairT, subst_cellData, subst_wordValue, subst_entry, LeanProofs.IPRA.Foundations.RuntimePermutationWords.subst_digit,
      subst_wordCode, ConciseIPRA.PTm.subst_succ]
    exact column_term _ _ _ _ _ _ _ _ _ _ (var 0) _ paired hm rows ha hk
  have selected := sum_delta_canonical (Γ := Γ) constBody q (entry R (digit m (wordCode m t) (succ k)))
    (wordValue R (succ T) m τ κ k d t)
    (colour_rows_at R Rc κ m q _ rows (digit_bound m (wordCode m t) (succ k) hk)).andE₁
    (by rw [const_body_at]; exact word_value_canonical _ _ _ _ _ _ _ _)
  rw [const_body_at] at selected
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms).eqTrans selected

private theorem column_sum_term (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] GaussianRationalFubini.column cellBody t
        (fstT (pairT q (cellData E R (succ T) m Rc τ κ k d)))
        (sndT (pairT q (cellData E R (succ T) m Rc τ κ k d))) ≐
      inst2 wordBody t (cellData E R (succ T) m Rc τ κ k d) := by
  rw [← GaussianRationalFubini.column_sum_body_at]
  exact (GaussianRationalFubini.column_sum_at cellBody t q _).eqTrans
    ((column_value E R T m Rc τ κ k q d t paired hm rows hk).eqTrans
      (word_body_at E R m Rc τ κ k d t (succ T)).eqSymm)

/-- For `k + 1 < m` the double sum of the cells, columns first, is the sum of the values of the
retained words. -/
theorem columns_value (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] GaussianRationalFubini.columnFirst cellBody q (count m) (cellData E R (succ T) m Rc τ κ k d) ≐
      GaussianRationalFiniteSum.sum wordBody (count m) (cellData E R (succ T) m Rc τ κ k d) := by
  have terms : Γ ⊢[PRAAx] termsEqual (GaussianRationalFubini.columnSumBody cellBody) wordBody (count m)
      (pairT q (cellData E R (succ T) m Rc τ κ k d)) (cellData E R (succ T) m Rc τ κ k d) := by
    unfold termsEqual
    ipra_enter [ht] with [paired, hm, rows, hk] using [subst_pairedPrefix, subst_colourRows, subst_le, subst_lt,
      subst_pairT, subst_cellData, subst_count, ConciseIPRA.PTm.subst_succ]
    exact column_sum_term _ _ _ _ _ _ _ _ _ _ (var 0) paired hm rows hk
  exact GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ terms

/-! ## The sum over the words -/

/-- The value of the word with the positions `k` and `k + 1` exchanged is the negative of the value
of the word. -/
theorem flip_value (ht : Γ ⊢[PRAAx] lt t (count m)) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] wordValue R b m τ κ k d (rankSwap m k t) ≐ qnegative (wordValue R b m τ κ k d t) := by
  have moved := (retained_transport m k t ht hk).andE₂
  have low : Γ ⊢[PRAAx] lowAddress R b m (wordCode m (rankSwap m k t)) k ≐ lowAddress R b m (wordCode m t) k :=
    (low_address_congr R b m k moved).eqTrans (low_swap R b m (wordCode m t) k hk)
  exact (qmul_congr (retained_sign_flip m k t ht hk)
    (qmul_congr (.eqRefl (signed (eqb κ τ) zero)) (delta_congr low (.eqRefl d)))).eqTrans
    (negative_product _ _).eqSymm

private theorem mapped_flip (ht : Γ ⊢[PRAAx] lt t (count m)) (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] inst2 wordBody (inst2 rankBody t (cellData E R b m Rc τ κ k d)) (cellData E R b m Rc τ κ k d) ≐
      qnegative (inst2 wordBody t (cellData E R b m Rc τ κ k d)) :=
  (word_body_at E R m Rc τ κ k d _ b).eqTrans
    ((word_value_congr (.eqRefl R) (.eqRefl b) (.eqRefl m) (.eqRefl τ) (.eqRefl κ) (.eqRefl k) (.eqRefl d)
      (rank_body_at E R m Rc τ κ k d t b)).eqTrans
      ((flip_value R m τ κ k d t b ht hk).eqTrans (negative_congr (word_body_at E R m Rc τ κ k d t b)).eqSymm))

/-- For `k + 1 < m` the sum of the values of the retained words is zero. -/
theorem words_cancel (hk : Γ ⊢[PRAAx] lt (succ k) m) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum wordBody (count m) (cellData E R b m Rc τ κ k d) ≐ qzero := by
  have range : Γ ⊢[PRAAx] boundedRange rankBody (count m) (cellData E R b m Rc τ κ k d) := by
    unfold boundedRange
    ipra_enter [ht] with [hk] using [subst_cellData, subst_count, subst_lt, ConciseIPRA.PTm.subst_succ]
    exact lt_congr (rank_body_at _ _ _ _ _ _ _ _ (var 0) _).eqSymm (.eqRefl _)
      (retained_transport _ _ _ ht hk).andE₁
  have inverse : Γ ⊢[PRAAx] inverseLaw rankBody rankBody (count m) (cellData E R b m Rc τ κ k d) := by
    unfold inverseLaw
    ipra_enter [ht] with [hk] using [subst_cellData, subst_count, subst_lt, ConciseIPRA.PTm.subst_succ]
    exact (rank_body_at _ _ _ _ _ _ _ _ _ _).eqTrans
      ((rank_congr (.eqRefl _) (.eqRefl _) (rank_body_at _ _ _ _ _ _ _ _ (var 0) _)).eqTrans
        (rank_involution _ _ _ ht hk))
  have flip : Γ ⊢[PRAAx] termsEqual (mappedBody wordBody rankBody) (negativeBody wordBody) (count m)
      (cellData E R b m Rc τ κ k d) (cellData E R b m Rc τ κ k d) := by
    unfold termsEqual
    ipra_enter [ht] with [hk] using [subst_cellData, subst_count, subst_lt, ConciseIPRA.PTm.subst_succ]
    exact mapped_flip _ _ _ _ _ _ _ _ (var 0) _ ht hk
  exact involution_cancel wordBody rankBody (count m) _ range inverse flip

/-! ## The rows without the column `k + 1` -/

private theorem absent_term (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hmk : Γ ⊢[PRAAx] le m (succ k)) :
    Γ ⊢[PRAAx] inst3 cellBody (fstT (pairT a (cellData E R (succ T) m Rc τ κ k d))) t
        (sndT (pairT a (cellData E R (succ T) m Rc τ κ k d))) ≐ qzero := by
  rw [← GaussianRationalFubini.row_body_at]
  exact (GaussianRationalFubini.row_entry cellBody a t _).eqTrans
    ((cell_body_at E R (succ T) m Rc τ κ k d a t).eqTrans
      (cell_absent E R T m Rc τ k q d a t paired hm rows ha hmk))

private theorem absent_row (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hmk : Γ ⊢[PRAAx] le m (succ k)) :
    Γ ⊢[PRAAx] GaussianRationalFubini.row cellBody a
        (fstT (pairT (count m) (cellData E R (succ T) m Rc τ κ k d)))
        (sndT (pairT (count m) (cellData E R (succ T) m Rc τ κ k d))) ≐ qzero := by
  rw [← GaussianRationalFubini.row_sum_body_at]
  refine (GaussianRationalFubini.row_sum_at cellBody a (count m) _).eqTrans
    (sum_zero_of_terms (GaussianRationalFubini.rowBody cellBody) (count m)
      (pairT a (cellData E R (succ T) m Rc τ κ k d)) ?_)
  unfold zeroTerms
  ipra_enter [ht] with [paired, hm, rows, ha, hmk] using [subst_pairedPrefix, subst_rowsBelow, subst_le, subst_lt,
    subst_pairT, subst_cellData, subst_count, ConciseIPRA.PTm.subst_succ]
  exact absent_term _ _ _ _ _ _ _ _ _ _ _ (var 0) paired hm rows ha hmk

/-- For `m ≤ k + 1` the double sum of the cells is zero. -/
theorem cells_absent (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hmk : Γ ⊢[PRAAx] le m (succ k)) :
    Γ ⊢[PRAAx] GaussianRationalFubini.rowFirst cellBody q (count m) (cellData E R (succ T) m Rc τ κ k d) ≐
      qzero := by
  refine sum_zero_of_terms (GaussianRationalFubini.rowSumBody cellBody) q
    (pairT (count m) (cellData E R (succ T) m Rc τ κ k d)) ?_
  unfold zeroTerms
  ipra_enter [ha] with [paired, hm, rows, hmk] using [subst_pairedPrefix, subst_rowsBelow, subst_le, subst_lt,
    subst_pairT, subst_cellData, subst_count, ConciseIPRA.PTm.subst_succ]
  exact absent_row _ _ _ _ _ _ _ _ _ _ (var 0) paired hm rows ha hmk

/-! ## The derivation kills the minor -/

/-- The coefficient of every degree `d` of the column-raising derivation applied to the minor is
zero. -/
theorem raising_sum_minor_zero (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) :
    Γ ⊢[PRAAx] raisingSum colourBody labelBody shiftBody
        (polynomialMinor E (succ T) m (horizon E (succ T) m)) (m * horizon E (succ T) m) (succ T)
        (columnData (succ T) Rc τ k) q d ≐ qzero := by
  refine (raising_sum_cells E R (succ T) m Rc τ κ k q d).eqTrans ?_
  refine .orE (lt_or_le (succ k) m) ?_ ?_
  · exact (GaussianRationalFubini.fubini cellBody q (count m) _).eqTrans
      ((columns_value E R T m Rc τ κ k q d paired.wk hm.wk rows.wk Prf.hyp0).eqTrans
        (words_cancel E R m Rc τ κ k d (succ T) Prf.hyp0))
  · exact cells_absent E R T m Rc τ κ k q d paired.wk hm.wk (rows_below_of_colour R Rc κ m q rows).wk Prf.hyp0

/-- The column-raising derivation of every colour `τ` and every column `k`, over the rows below
`q`, kills the minor of a paired label matrix whose rows are below `q` and have one colour, at a
radix `succ T` with `m ≤ T`. -/
theorem column_raising_kills_minor (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ m q) :
    Γ ⊢[PRAAx] rowVanishes
      (columnDerived (polynomialMinor E (succ T) m (horizon E (succ T) m)) (m * horizon E (succ T) m) (succ T)
        Rc τ k q)
      (m * horizon E (succ T) m) := by
  unfold rowVanishes
  ipra_enter [he] with [paired, hm, rows] using [subst_pairedPrefix, subst_colourRows, subst_le, columnDerived,
    subst_derivedRow, subst_columnData, subst_polynomialMinor, subst_horizon, PTm.subst_mul,
    ConciseIPRA.PTm.subst_succ]
  exact (derived_row_coefficient colourBody labelBody shiftBody _ _ _ _ _ (var 0)).eqTrans
    (raising_sum_minor_zero _ _ _ _ _ _ _ _ _ (var 0) paired hm rows)

end Minor

/-- The column-raising derivation of every colour `τ` and every column `k`, over the rows below
`q`, kills the minor of a filling column `c` whose label matrix pairs a row list `R` with the column
ordinals, if the rows of `R` are below `q` and have one colour, at a radix `succ T` at least the
height of the column plus one. -/
theorem column_raising_kills_column (c R T Rc τ κ k q : PTm n)
    (paired : Γ ⊢[PRAAx] pairedPrefix (fstT c) R (sndT c)) (hm : Γ ⊢[PRAAx] le (sndT c) T)
    (rows : Γ ⊢[PRAAx] colourRows R Rc κ (sndT c) q) :
    Γ ⊢[PRAAx] rowVanishes (columnDerived (columnMinor c (succ T)) (columnDegree c (succ T)) (succ T) Rc τ k q)
      (columnDegree c (succ T)) :=
  column_raising_kills_minor (fstT c) R T (sndT c) Rc τ κ k q paired hm rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSemiMinor
