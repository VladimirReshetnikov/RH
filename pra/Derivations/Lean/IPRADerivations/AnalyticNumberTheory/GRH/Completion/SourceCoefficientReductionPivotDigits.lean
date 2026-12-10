import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalBorderingCofactorCoefficient

/-!
# Kronecker digits and row projections of exponents represented by label counts

An exponent `e` is *represented* by a vector `A` of label multiplicities at the radix `succ T` if
`substitutedExponent A (succ T) N ≐ e` and the total multiplicity `totalDegree A N` is at most `T`.
The digits of a represented exponent are the multiplicities, so its row projection
`degreeRowProjection (succ T) e N u B` is the weighted count of `A`.

Statements, for arbitrary terms in an arbitrary context:

* `projection_congr`: the row projection respects equality of the exponent;
* `projection_of_counts`: the row projection of a represented exponent is the weighted count of the
  representing multiplicities;
* `projection_add`: the row projection is additive on two represented exponents whose total
  multiplicities add up to at most `T`;
* `digit_add_power`: adding `b ^ l` to an exponent whose digit at `l` is zero makes that digit one;
* `supported_counts`: a degree with a nonzero coefficient in a filling prefix is represented by the
  multiplicities of its trace, of total multiplicity the total height of the prefix;
* `address_counts`, `address_projection`: the address of a determinant word is represented by the
  histogram of its selected labels, and its row projection is the row projection of the word;
* `word_label_range`, `retained_label_range`: the selected labels of every word of a label matrix
  that pairs a row list with the column ordinals are below a bound on those pairs;
* `trace_labels_bound_of_columns`: the labels of every trace of a filling prefix are below a bound
  on the cells of its label matrices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotDigits

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotLayout
  (columnsLabelRange columns_label_range_at rowLabelsBelow row_labels_below_at)
open TerminalBorderingCofactorCoefficient (retainedLabelRange)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at)
open TerminalFillingKronecker
  (substitutedExponent totalDegree labelCounts labelRange weightedCounts mergeCounts
    substituted_exponent_digit merge_counts_exponent merge_counts_total_degree weighted_counts_merge
    weighted_counts_congr weighted_label_counts label_power_sum_as_substitution label_counts_total_degree)
open TerminalFillingPolynomialMinor
  (selectedLabelWord selected_label_at termAddress term_address_as_label_power_sum)
open TerminalFillingRowProjection (rowWeight wordRowProjection degreeRowProjection)
open TerminalFillingSupportTrace (coefficientSupported trace_addresses_recover_degree)
open TerminalFillingTraceLabelCounts
  (traceCounts traceLabelsBound traceHeightSum degreeCounts trace_count_invariant factorLabels)

open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Row projections of represented exponents -/

/-- The row projection respects equality of the exponent. -/
theorem projection_congr (b N u B : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] degreeRowProjection b e N u B ≐ degreeRowProjection b e' N u B := by
  ipra_congr (degreeRowProjection (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl b, h, .eqRefl N, .eqRefl u, .eqRefl B] using [degreeRowProjection]

/-- The row projection of a represented exponent is the weighted count of the representing
multiplicities. -/
theorem projection_of_counts (A T N u B e : PTm n)
    (rep : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ e) (total : Γ ⊢[PRAAx] le (totalDegree A N) T) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) e N u B ≐ weightedCounts rowWeight A (pairT u B) N := by
  unfold degreeRowProjection
  refine weighted_counts_congr rowWeight _ _ _ N ?_
  ipra_enter [hi] with [rep, total] using [substitutedExponent, totalDegree]
  exact (degree_counts_at _ _ _ (var 0) hi).eqTrans
    ((congrAp2 remF (congrAp2 quoF rep.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      (substituted_exponent_digit _ _ _ (var 0) total hi))

/-- The row projection is additive on two represented exponents whose total multiplicities add up
to at most `T`. -/
theorem projection_add (A₁ A₂ T N u B e₁ e₂ : PTm n)
    (rep₁ : Γ ⊢[PRAAx] substitutedExponent A₁ (succ T) N ≐ e₁)
    (rep₂ : Γ ⊢[PRAAx] substitutedExponent A₂ (succ T) N ≐ e₂)
    (total : Γ ⊢[PRAAx] le (totalDegree A₁ N + totalDegree A₂ N) T) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) (e₁ + e₂) N u B ≐
      degreeRowProjection (succ T) e₁ N u B + degreeRowProjection (succ T) e₂ N u B :=
  let t₁ := le_trans (le_add_right (totalDegree A₁ N) (totalDegree A₂ N)) total
  let t₂ := le_trans
    (le_congr (.eqRefl _) (add_comm _ _) (le_add_right (totalDegree A₂ N) (totalDegree A₁ N))) total
  let repM := (merge_counts_exponent A₁ A₂ (succ T) N).eqTrans (congrAdd rep₁ rep₂)
  (projection_of_counts _ T N u B _ repM (le_congr (merge_counts_total_degree A₁ A₂ N).eqSymm (.eqRefl _) total)).eqTrans
    ((weighted_counts_merge rowWeight A₁ A₂ (pairT u B) N).eqTrans
      (congrAdd (projection_of_counts A₁ T N u B e₁ rep₁ t₁).eqSymm
        (projection_of_counts A₂ T N u B e₂ rep₂ t₂).eqSymm))

/-! ## One digit -/

/-- Adding `b ^ l` to an exponent whose digit at `l` is zero makes that digit one. -/
theorem digit_add_power (b l x : PTm n) (hb : Γ ⊢[PRAAx] le two b) (h : Γ ⊢[PRAAx] dg b l x ≐ zero) :
    Γ ⊢[PRAAx] dg b l (x + pw b l) ≐ one :=
  let bpos := Common.pos_of_two_le hb
  let moved := (congrAp2 quoF (congrAdd (.eqRefl x) (Common.mul_one_right' _)) (.eqRefl _)).eqTrans
    (Division.div_mod_add_mul (x := x) (k := one) (Common.pos_pw bpos l)).andE₁
  let decomposed := congrAdd ((div_mod_at (x := quo x (pw b l)) bpos).andE₁.eqTrans
    ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))) (.eqRefl one)
  (congrAp2 remF moved (.eqRefl b)).eqTrans (div_mod_unique_at bpos decomposed hb).andE₂

/-! ## Supported degrees and word addresses -/

/-- A degree with a nonzero coefficient in a filling prefix is represented by the label
multiplicities of its trace; their total is the total height of the prefix. -/
theorem supported_counts (F d e N T : PTm n) (support : Γ ⊢[PRAAx] coefficientSupported F (succ T) d e)
    (range : Γ ⊢[PRAAx] traceLabelsBound F (succ T) d e N) :
    Γ ⊢[PRAAx] (substitutedExponent (traceCounts F (succ T) d e N d) (succ T) N ≐ e) ⋏
      (totalDegree (traceCounts F (succ T) d e N d) N ≐ traceHeightSum F d d) :=
  let result := trace_count_invariant F (succ T) d e N d range (le_refl _)
  .andI (result.andE₁.eqTrans (trace_addresses_recover_degree F (succ T) d e support)) result.andE₂

/-- The address of a determinant word is represented by the histogram of its selected labels, whose
total is the dimension. -/
theorem address_counts (E b m W N : PTm n)
    (range : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m W m) m N) :
    Γ ⊢[PRAAx] (substitutedExponent (labelCounts (selectedLabelWord E m W m) b m N) b N ≐
        termAddress E b m W m) ⋏
      (totalDegree (labelCounts (selectedLabelWord E m W m) b m N) N ≐ m) :=
  .andI ((label_power_sum_as_substitution _ b m N range).eqSymm.eqTrans
      (term_address_as_label_power_sum E b m W m).eqSymm)
    (label_counts_total_degree _ b m N range)

/-- The row projection of the address of a determinant word is the row projection of the word. -/
theorem address_projection (E T m W N u B : PTm n)
    (range : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m W m) m N) (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) (termAddress E (succ T) m W m) N u B ≐
      wordRowProjection E m W u B :=
  let counts := address_counts E (succ T) m W N range
  (projection_of_counts _ T N u B _ counts.andE₁ (le_congr counts.andE₂.eqSymm (.eqRefl _) hm)).eqTrans
    (weighted_label_counts rowWeight (selectedLabelWord E m W m) (succ T) (pairT u B) m N range)

/-! ## Label bounds -/

/-- If the label matrix `E` pairs the row list `R` with the column ordinals on the block `m` and all
those pairs are below `N`, the selected labels of every word are below `N`. -/
theorem word_label_range (E R m W N : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N) :
    Γ ⊢[PRAAx] labelRange (selectedLabelWord E m W m) m N := by
  unfold labelRange
  ipra_enter [hi] with [paired, below]
  exact lt_congr ((selected_label_at _ _ _ _ (var 0) hi).eqTrans
      (paired_prefix_at _ _ _ _ (var 0) paired (digit_bound _ _ _ hi) hi)).eqSymm (.eqRefl _)
    (row_labels_below_at _ _ _ _ (var 0) below (digit_bound _ _ _ hi) hi)

/-- Under the same hypotheses the selected labels of all retained words are below `N`. -/
theorem retained_label_range (E R m N : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N) : Γ ⊢[PRAAx] retainedLabelRange E m N := by
  unfold retainedLabelRange
  ipra_enter [ht] with [paired, below]
  exact word_label_range _ _ _ _ _ paired below

/-- If all cells of the label matrices of the first `d` columns of a filling are below `N`, the
labels of every trace of the prefix are below `N`. -/
theorem trace_labels_bound_of_columns (F b d e N : PTm n) (h : Γ ⊢[PRAAx] columnsLabelRange F d N) :
    Γ ⊢[PRAAx] traceLabelsBound F b d e N := by
  unfold traceLabelsBound labelRange
  ipra_enter [hk, hi] with [h]
  dsimp only [factorLabels]
  exact lt_congr (selected_label_at _ _ _ _ (var 0) hi).eqSymm (.eqRefl _)
    (columns_label_range_at _ _ _ _ _ (var 0) h (Common.monus_succ_lt _ _ hk) (digit_bound _ _ _ hi) hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotDigits
