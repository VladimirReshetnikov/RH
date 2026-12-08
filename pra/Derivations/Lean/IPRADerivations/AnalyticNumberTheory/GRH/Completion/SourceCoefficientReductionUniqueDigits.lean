import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiFillingSplits

/-!
# Digits of word addresses and of filling degrees at the labels of an arbitrary column

`SourceCoefficientReductionSemiLowAddress.address_digit` and the digit equation of
`SourceCoefficientReductionSemiFillingSplits` are stated for the labels `pairT a (k + 1)` of the
column that a column-raising derivation differentiates. This module states them for the labels
`pairT a k` of an arbitrary column ordinal `k`.

Proved, for arbitrary terms in an arbitrary context:

* `address_digit_at`, `address_digit_absent_at`: for a label matrix `E` that pairs the row list `R`
  with the column ordinals on the block `m`, at the radix `succ T` with `m ≤ T` and rows below `q`,
  the digit of the address of a word `w` at the label `pairT a k`, `a < q`, is the bit
  `eqb R[w_k] a` if `k < m` and is zero if `m ≤ k`;
* `split_digit_at`: for a coloured filling whose heights add up to at most `T`, at the radix
  `succ T`, at a split `i ≤ x` with a nonzero coefficient of the prefix of `d < D` columns at `i` and
  a nonzero coefficient of the minor of the column `d` at `x - i`, the digit of `x` at the label
  `pairT a k`, `a < q`, is the sum of the digits of `i` and of `x - i`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDigits

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotColumnRaw (raw_counts)
open SourceCoefficientReductionPivotDigits (supported_counts trace_labels_bound_of_columns)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree)
open SourceCoefficientReductionSemiEuler (digit_split_of_counts)
open SourceCoefficientReductionSemiFillingSplits
  (colouredFilling coloured_column_at heightSum prefix_height_le columns_label_range rows_label_range)
open SourceCoefficientReductionSemiLowAddress (rowsBelow labelBound)
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix)
open TerminalFillingKronecker (label_count_at_column label_count_at)
open TerminalFillingPolynomialMinor
  (selectedLabelWord subst_selectedLabelWord termAddress term_address_digit)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon)

open private selected_paired word_labels_range word_labels_layout eqb_pair_left from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionSemiLowAddress

open private countLabel count_term_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingKronecker

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The label `pairT a k` of a row `a < q` is below the label bound. -/
theorem label_below_bound (q m k a : PTm n) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] lt (pairT a k) (labelBound q m k) :=
  Order.lt_succ_of_le (pairT_mono (le_of_lt ha) (le_trans (le_succ_self k) (le_add_left (succ k) m)))

/-- At the radix `succ T` with `m ≤ T`, for `k < m` and rows below `q`: the digit of the address of
a word at the label `pairT a k`, `a < q`, is the bit `eqb R[w_k] a`. -/
theorem address_digit_at (E R T m w k q a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hm : Γ ⊢[PRAAx] le m T) (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q)
    (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a k) (termAddress E (succ T) m w m) ≐ eqb (entry R (digit m w k)) a := by
  have hl := label_below_bound q m k a ha
  exact (term_address_digit E T m w m (labelBound q m k) (pairT a k)
      (word_labels_range E R m w k q paired rows) hm hl).eqTrans
    ((label_count_at_column (selectedLabelWord E m w m) (succ T) m (labelBound q m k) (pairT a k) k
        hl hk (snd_pair a k) (word_labels_layout E R m w paired)).eqTrans
      ((Common.congrEqb (selected_paired E R m w k paired hk) (.eqRefl _)).eqTrans
        (eqb_pair_left _ a k)))

private theorem absent_term (E R m w k a i : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hmk : Γ ⊢[PRAAx] le m k) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] eqb (entry (selectedLabelWord E m w m) i) (pairT a k) ≐ zero := by
  refine eqb_of_ne (.impI ?_)
  have same : (entry (selectedLabelWord E m w m) i ≐ pairT a k) :: Γ ⊢[PRAAx] i ≐ k :=
    LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap.pair_second
      ((selected_paired E R m w i paired.wk hi.wk).eqSymm.eqTrans Prf.hyp0)
  exact .impE (Common.ne_of_lt (lt_of_lt_of_le hi hmk)).wk same

/-- At the radix `succ T` with `m ≤ T`, for `m ≤ k` and rows below `q`: the digit of the address of
a word at the label `pairT a k`, `a < q`, is zero. -/
theorem address_digit_absent_at (E R T m w k q a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hm : Γ ⊢[PRAAx] le m T) (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q)
    (hmk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a k) (termAddress E (succ T) m w m) ≐ zero := by
  have hl := label_below_bound q m k a ha
  refine (term_address_digit E T m w m (labelBound q m k) (pairT a k)
      (word_labels_range E R m w k q paired rows) hm hl).eqTrans
    ((label_count_at (selectedLabelWord E m w m) (succ T) m (labelBound q m k) (pairT a k) hl).eqTrans
      (sum_zero_of_bounded _ _ _ ?_))
  ipra_enter [hi] with [paired, hmk] using [subst_pairedPrefix, subst_selectedLabelWord, subst_pairT]
  exact (count_term_at _ _ _ (var 0)).eqTrans (absent_term _ _ _ _ _ _ (var 0) paired hmk hi)

/-- At a split `i` of a degree `x` with a nonzero coefficient of the prefix of `d` columns at `i`
and a nonzero coefficient of the minor of the column `d` at `x - i`, the digit of `x` at the label
`pairT a k`, `a < q`, is the sum of the digits of the two parts. -/
theorem split_digit_at (F Rw Rc κs q D T k d a x i : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (hd : Γ ⊢[PRAAx] lt d D) (ha : Γ ⊢[PRAAx] lt a q) (hi : Γ ⊢[PRAAx] le i x)
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] dg (succ T) (pairT a k) x ≐ dg (succ T) (pairT a k) i + dg (succ T) (pairT a k) (monus x i) := by
  have col := coloured_column_at F Rw Rc κs q D d layout hd
  have range := trace_labels_bound_of_columns F (succ T) d i (labelBound q T k)
    (columns_label_range F Rw Rc κs q D T k d layout heights (le_of_lt hd))
  have rep₁ := supported_counts F d i (labelBound q T k) T hP range
  have rep₂ := raw_counts (fstT (entry F d)) (entry Rw d) (sndT (entry F d)) T (labelBound q T k) (monus x i)
    col.andE₁ (rows_label_range F Rw Rc κs q D T k d layout heights hd) hQ
  have total := le_congr (congrAdd rep₁.andE₂ rep₂.andE₂).eqSymm (.eqRefl T)
    (prefix_height_le F D T d heights hd)
  exact digit_split_of_counts _ _ T (labelBound q T k) (pairT a k) x i hi
    rep₁.andE₁ rep₂.andE₁ total (label_below_bound q T k a ha)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueDigits
