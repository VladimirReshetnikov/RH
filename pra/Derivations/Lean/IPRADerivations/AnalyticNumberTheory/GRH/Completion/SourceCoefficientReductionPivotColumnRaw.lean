import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotDigits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionMinorCongruence

/-!
# Coefficients of one minor of a paired label matrix at an arbitrary large radix

`rawCoefficient E b m x` is the coefficient of degree `x` of the minor of dimension `m` of the label
matrix `E` at the radix `b`, read at the computed horizon. The label matrix pairs a row list `R`
with the column ordinals (`pairedPrefix E R m`), all those pairs are below `N`
(`rowLabelsBelow R m N`), and the radix is `succ T` with `m ≤ T`. The row projection is
`degreeRowProjection (succ T) x N u B`.

Statements, for arbitrary terms in an arbitrary context:

* `raw_support`: a nonzero coefficient lies within the horizon and is the address of the retained
  word found by the support search; `raw_counts` represents it by the label histogram of that word,
  and `raw_projection` reads its row projection from that word;
* `raw_absent_projection`: if the row `u` is absent from `R`, the row projection is zero;
* `raw_block_congr`: label matrices with equal cells on the block `m` have the same coefficients.

For dimension `succ m` with distinct rows whose last row `R[m]` is `u`, and `B ≥ 2`:

* `raw_top_projection_le`: the row projection of a degree with a nonzero coefficient is at most
  `B ^ m`;
* `raw_top_split`: if it is `B ^ m`, the degree is `x₀ + (succ T) ^ pairT u m` and the coefficient
  is the coefficient of degree `x₀` of the prefix minor of dimension `m`;
* `raw_top_lift`: for a degree `x'` with a nonzero coefficient in the prefix minor, the coefficient
  of degree `x' + (succ T) ^ pairT u m` of the minor of dimension `succ m` is that coefficient, and
  the row projection of that degree is `B ^ m`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotColumnRaw

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminant (wordCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (pw_lt_exp)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertion (insertedWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationInsertionParity (appended_maximum)
open LeanProofs.IPRA.Foundations.RuntimePermutationInverse (preimage preimage_spec digit_injective)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (digit subst_digit digit_bound count distinct permutationBit subst_permutationBit retained_valid
    retained_bound checker_reflection)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionMinorCongruence (cellsEqual computed_minor_congr horizon_congr)
open SourceCoefficientReductionPivotDigits
  (projection_congr address_counts address_projection word_label_range retained_label_range)
open SourceCoefficientReductionPivotLayout (rowLabelsBelow row_labels_below_at)
open TerminalBorderingCofactorCoefficient
  (parentDegree minor_coefficient_at_top_digit minor_coefficient_at_appended_word)
open TerminalBorderingCofactorWord (appendedRank appended_rank_spec appended_address)
open TerminalBorderingSelectedLabel (pairedPrefix paired_prefix_at row_label_digit)
open TerminalFillingKronecker (substitutedExponent totalDegree labelCounts)
open TerminalFillingMinorSupport (coefficientWord minor_coefficient_word_support)
open TerminalFillingPolynomialMinor
  (polynomialMinor subst_polynomialMinor horizon subst_horizon horizon_covers exponentAt subst_exponentAt
    termAddress subst_termAddress term_address_zero term_address_succ term_address_bound selectedLabelWord)
open TerminalFillingRowProjection
  (rowAbsent wordRowProjection degreeRowProjection word_row_projection_at_selected_column
    word_row_projection_of_absent_row)

open private bound_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The coefficient reader -/

/-- The coefficient of degree `x` of the minor of dimension `m` of the label matrix `E` at the
radix `b`, read at the computed horizon. -/
def rawCoefficient (E b m x : PTm n) : PTm n :=
  exponentCoefficient (polynomialMinor E b m (horizon E b m)) (m * horizon E b m) x

ipra_subst rawCoefficient [subst_exponentCoefficient, subst_polynomialMinor, subst_horizon, PTm.subst_mul]

theorem raw_coefficient_congr (E b : PTm n) {m m' x x' : PTm n} (hm : Γ ⊢[PRAAx] m ≐ m')
    (hx : Γ ⊢[PRAAx] x ≐ x') : Γ ⊢[PRAAx] rawCoefficient E b m x ≐ rawCoefficient E b m' x' := by
  ipra_congr (rawCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl E, .eqRefl b, hm, hx]
    using [subst_rawCoefficient]

/-- Label matrices with equal cells on the block `m` have the same coefficients. -/
theorem raw_block_congr (E E' b m x : PTm n) (h : Γ ⊢[PRAAx] cellsEqual E E' m) :
    Γ ⊢[PRAAx] rawCoefficient E b m x ≐ rawCoefficient E' b m x := by
  unfold rawCoefficient
  ipra_congr (exponentCoefficient (var 0) (var 2 * var 1) (var 3) : PTm 4)
    with [computed_minor_congr E E' b m h, horizon_congr E E' b m h, .eqRefl m, .eqRefl x]
    using [subst_exponentCoefficient, PTm.subst_mul]

/-- A nonzero coefficient lies within the horizon and is the address of the retained word found by
the support search. -/
theorem raw_support (E b m x : PTm n) (support : Γ ⊢[PRAAx] neg (rawCoefficient E b m x ≐ qzero)) :
    Γ ⊢[PRAAx] le x (m * horizon E b m) ⋏ (lt (coefficientWord E b m x) (count m) ⋏
      (termAddress E b m (wordCode m (coefficientWord E b m x)) m ≐ x)) := by
  have he : Γ ⊢[PRAAx] le x (m * horizon E b m) :=
    .orE (lt_or_le (m * horizon E b m) x)
      (.botE _ (.impE support.wk (exponent_outside _ _ _ Prf.hyp0))) Prf.hyp0
  have live : Γ ⊢[PRAAx] neg (entry (polynomialMinor E b m (horizon E b m))
      (monus (m * horizon E b m) x) ≐ qzero) :=
    .impI (.impE support.wk ((exponent_inside _ _ _ he).wk.eqTrans Prf.hyp0))
  exact he.andI (minor_coefficient_word_support E b m x he live)

/-! ## Label counts and the row projection of a supported degree -/

/-- A degree with a nonzero coefficient is represented by the label histogram of its word, of total
multiplicity `m`. -/
theorem raw_counts (E R m T N x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x ≐ qzero)) :
    Γ ⊢[PRAAx] (substitutedExponent (labelCounts (selectedLabelWord E m
        (wordCode m (coefficientWord E (succ T) m x)) m) (succ T) m N) (succ T) N ≐ x) ⋏
      (totalDegree (labelCounts (selectedLabelWord E m
        (wordCode m (coefficientWord E (succ T) m x)) m) (succ T) m N) N ≐ m) := by
  let W := wordCode m (coefficientWord E (succ T) m x)
  have word := raw_support E (succ T) m x support
  have counts := address_counts E (succ T) m W N (word_label_range E R m W N paired below)
  exact (counts.andE₁.eqTrans word.andE₂.andE₂).andI counts.andE₂

/-- The row projection of a degree with a nonzero coefficient is the row projection of its word. -/
theorem raw_projection (E R m T N u B x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N) (radix : Γ ⊢[PRAAx] le m T)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x ≐ qzero)) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) x N u B ≐
      wordRowProjection E m (wordCode m (coefficientWord E (succ T) m x)) u B := by
  let W := wordCode m (coefficientWord E (succ T) m x)
  have word := raw_support E (succ T) m x support
  exact (projection_congr (succ T) N u B word.andE₂.andE₂.eqSymm).eqTrans
    (address_projection E T m W N u B (word_label_range E R m W N paired below) radix)

/-- If the row `u` is absent from the row list, the row projection of a degree with a nonzero
coefficient is zero. -/
theorem raw_absent_projection (E R m T N u B x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m)
    (below : Γ ⊢[PRAAx] rowLabelsBelow R m N) (radix : Γ ⊢[PRAAx] le m T)
    (absent : Γ ⊢[PRAAx] rowAbsent R m u)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x ≐ qzero)) :
    Γ ⊢[PRAAx] degreeRowProjection (succ T) x N u B ≐ zero :=
  (raw_projection E R m T N u B x paired below radix support).eqTrans
    (word_row_projection_of_absent_row E R m _ u B paired absent)

/-! ## A word whose last row is in the last column -/

private theorem digit_below_last (m W k : PTm n) (perm : Γ ⊢[PRAAx] permutationBit (succ m) W ≐ one)
    (last : Γ ⊢[PRAAx] digit (succ m) W m ≐ m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] lt (digit (succ m) W k) m := by
  have hk' : Γ ⊢[PRAAx] lt k (succ m) := lt_of_lt_of_le hk (le_succ_self m)
  have hm : Γ ⊢[PRAAx] lt m (succ m) := Order.lt_succ_of_le (le_refl m)
  have ne : Γ ⊢[PRAAx] neg (digit (succ m) W k ≐ m) :=
    .impI (lt_irrefl _ _ (lt_congr
      (digit_injective (succ m) W k m perm.wk hk'.wk hm.wk (Prf.hyp0.eqTrans last.wk.eqSymm))
      (.eqRefl _) hk.wk))
  exact Order.lt_of_le_of_ne (Order.le_of_lt_succ (digit_bound (succ m) W k hk')) ne

/-- If the last digit of a permutation word of length `succ m` is `m`, the address of its first `m`
positions is within the horizon of the prefix minor. -/
theorem prefix_address_bound (E b m W : PTm n) (perm : Γ ⊢[PRAAx] permutationBit (succ m) W ≐ one)
    (last : Γ ⊢[PRAAx] digit (succ m) W m ≐ m) :
    Γ ⊢[PRAAx] le (termAddress E b (succ m) W m) (m * horizon E b m) := by
  ipra_qfind_upto m with (le (termAddress (Syn.shift E) (Syn.shift b) (succ (Syn.shift m)) (Syn.shift W) (var 0))
      (var 0 * horizon (Syn.shift E) (Syn.shift b) (Syn.shift m))) (le_QF _ _)
    [subst_le, subst_termAddress, subst_horizon, PTm.subst_mul, ConciseIPRA.PTm.subst_succ]
  · exact le_congr (term_address_zero _ _ _ _).eqSymm (zero_mul _).eqSymm (le_refl zero)
  · ipra_step [ih, hlt] with [perm, last] using [subst_permutationBit, subst_digit, ConciseIPRA.PTm.subst_succ]
    exact le_congr (term_address_succ _ _ _ _ _).eqSymm (by ipra_ring)
      (Common.add_le_add ih (bound_at _ _ _ _ _ (var 0) (horizon_covers _ _ _)
        (digit_below_last _ _ (var 0) perm last hlt) hlt))

/-! ## The restored row in the last position -/

section Top

variable (E R m T N u B : PTm n)

/-- The label of the restored box. -/
private theorem restored_label (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (target : Γ ⊢[PRAAx] entry R m ≐ u) : Γ ⊢[PRAAx] cell E m m ≐ pairT u m :=
  (paired_prefix_at E R (succ m) m m paired (Order.lt_succ_of_le (le_refl m))
    (Order.lt_succ_of_le (le_refl m))).eqTrans (congrPairT target (.eqRefl m))

/-- The word of a degree with a nonzero coefficient puts the last row in a column `k ≤ m`, and the
row projection of the degree is `B ^ k`. -/
private theorem top_word (x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m)) (below : Γ ⊢[PRAAx] rowLabelsBelow R (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T) (target : Γ ⊢[PRAAx] entry R m ≐ u)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) (succ m) x ≐ qzero)) :
    Γ ⊢[PRAAx] lt (preimage (succ m) (wordCode (succ m) (coefficientWord E (succ T) (succ m) x)) m) (succ m) ⋏
      ((digit (succ m) (wordCode (succ m) (coefficientWord E (succ T) (succ m) x))
          (preimage (succ m) (wordCode (succ m) (coefficientWord E (succ T) (succ m) x)) m) ≐ m) ⋏
        (degreeRowProjection (succ T) x N u B ≐
          pw B (preimage (succ m) (wordCode (succ m) (coefficientWord E (succ T) (succ m) x)) m))) := by
  let t := coefficientWord E (succ T) (succ m) x
  let W := wordCode (succ m) t
  have word := raw_support E (succ T) (succ m) x support
  have ht : Γ ⊢[PRAAx] lt t (count (succ m)) := word.andE₂.andE₁
  have perm : Γ ⊢[PRAAx] permutationBit (succ m) W ≐ one :=
    (checker_reflection (succ m) W).iffMpr (retained_valid (succ m) t ht)
  have found := preimage_spec (succ m) W m (retained_bound (succ m) t ht) perm
    (Order.lt_succ_of_le (le_refl m))
  exact found.andE₁.andI (found.andE₂.andI
    ((raw_projection E R (succ m) T N u B x paired below radix support).eqTrans
      (word_row_projection_at_selected_column E R (succ m) W m _ u B paired distinctRows perm
        found.andE₂ found.andE₁ target)))

/-- The row projection of a degree with a nonzero coefficient is at most `B ^ m`. -/
theorem raw_top_projection_le (x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m)) (below : Γ ⊢[PRAAx] rowLabelsBelow R (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T) (target : Γ ⊢[PRAAx] entry R m ≐ u)
    (hB : Γ ⊢[PRAAx] le two B)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) (succ m) x ≐ qzero)) :
    Γ ⊢[PRAAx] le (degreeRowProjection (succ T) x N u B) (pw B m) := by
  have found := top_word E R m T N u B x paired distinctRows below radix target support
  exact le_congr found.andE₂.andE₂.eqSymm (.eqRefl _)
    (pw_le_pw_exp (le_trans (le_succ_self one) hB) (Order.le_of_lt_succ found.andE₁))

/-- At the top row projection the degree splits off the exponent of the restored box, and the
coefficient is a coefficient of the prefix minor. -/
theorem raw_top_split (x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m)) (below : Γ ⊢[PRAAx] rowLabelsBelow R (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T) (target : Γ ⊢[PRAAx] entry R m ≐ u)
    (hB : Γ ⊢[PRAAx] le two B)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) (succ m) x ≐ qzero))
    (top : Γ ⊢[PRAAx] degreeRowProjection (succ T) x N u B ≐ pw B m) :
    Γ ⊢[PRAAx] le (pw (succ T) (pairT u m)) x ⋏
      (rawCoefficient E (succ T) (succ m) x ≐
        rawCoefficient E (succ T) m (monus x (pw (succ T) (pairT u m)))) := by
  let b := succ T
  let t := coefficientWord E b (succ m) x
  let W := wordCode (succ m) t
  let k := preimage (succ m) W m
  let x₀ := termAddress E b (succ m) W m
  let P := pw b (pairT u m)
  let L := horizon E b (succ m)
  let L' := horizon E b m
  have word := raw_support E b (succ m) x support
  have ht : Γ ⊢[PRAAx] lt t (count (succ m)) := word.andE₂.andE₁
  have perm : Γ ⊢[PRAAx] permutationBit (succ m) W ≐ one :=
    (checker_reflection (succ m) W).iffMpr (retained_valid (succ m) t ht)
  have found := top_word E R m T N u B x paired distinctRows below radix target support
  have hm : Γ ⊢[PRAAx] lt m (succ m) := Order.lt_succ_of_le (le_refl m)
  have keq : Γ ⊢[PRAAx] k ≐ m :=
    .orE (lt_or_eq_of_le (Order.le_of_lt_succ found.andE₁))
      (lt_irrefl _ _ (lt_congr (found.andE₂.andE₂.wk.eqSymm.eqTrans top.wk) (.eqRefl _)
        (pw_lt_exp hB.wk Prf.hyp0))) Prf.hyp0
  have lastDigit : Γ ⊢[PRAAx] digit (succ m) W m ≐ m := by
    refine Prf.eqTrans ?_ found.andE₂.andE₁
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (succ m), .eqRefl W, keq.eqSymm]
  have label := restored_label E R m u paired target
  have lastExponent : Γ ⊢[PRAAx] exponentAt E b (digit (succ m) W m) m ≐ exponentAt E b m m := by
    ipra_congr (exponentAt (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl E, .eqRefl b, lastDigit, .eqRefl m] using [subst_exponentAt]
  have stepAddress : Γ ⊢[PRAAx] termAddress E b (succ m) W (succ m) ≐ parentDegree E b m x₀ :=
    (term_address_succ E b (succ m) W m).eqTrans (congrAdd (.eqRefl _) lastExponent)
  have degree : Γ ⊢[PRAAx] x ≐ parentDegree E b m x₀ := word.andE₂.andE₂.eqSymm.eqTrans stepAddress
  have split : Γ ⊢[PRAAx] x ≐ x₀ + P :=
    degree.eqTrans (congrAdd (.eqRefl x₀) (congrAp2 powF label (.eqRefl b)))
  have ha : Γ ⊢[PRAAx] lt (pairT (entry R m) m) N := row_labels_below_at R (succ m) N m m below hm hm
  have range := word_label_range E R (succ m) W N paired below
  have wanted : Γ ⊢[PRAAx] dg b (pairT (entry R m) m) (parentDegree E b m x₀) ≐ one :=
    (congrAp2 remF (congrAp2 quoF stepAddress.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans
      ((row_label_digit E R (succ m) W m k m T N perm found.andE₂.andE₁ found.andE₁ paired distinctRows
        range radix hm ha).eqTrans (eqb_of_eq keq))
  have parentLe : Γ ⊢[PRAAx] le (parentDegree E b m x₀) (succ m * L) :=
    le_congr degree (.eqRefl _) word.andE₁
  have childLe : Γ ⊢[PRAAx] le x₀ (m * L') := prefix_address_bound E b m W perm lastDigit
  have entries := minor_coefficient_at_top_digit E R m T N L L' x₀ paired distinctRows
    (retained_label_range E R (succ m) N paired below) radix ha wanted (horizon_covers E b (succ m))
    (horizon_covers E b m) parentLe childLe
  have rest : Γ ⊢[PRAAx] monus x P ≐ x₀ := (congrMonus split (.eqRefl P)).eqTrans (add_monus x₀ P)
  refine .andI (le_congr (.eqRefl P) ((add_comm P x₀).eqTrans split.eqSymm) (le_add_right P x₀)) ?_
  exact (raw_coefficient_congr E b (.eqRefl (succ m)) degree).eqTrans
    ((exponent_inside _ _ _ parentLe).eqTrans (entries.eqTrans
      ((exponent_inside _ _ _ childLe).eqSymm.eqTrans (raw_coefficient_congr E b (.eqRefl m) rest.eqSymm))))

/-- A degree with a nonzero coefficient in the prefix minor lifts to the degree with the restored
box in the last position: the coefficients agree and the row projection is `B ^ m`. -/
theorem raw_top_lift (x' : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R (succ m))
    (distinctRows : Γ ⊢[PRAAx] distinct R (succ m)) (below : Γ ⊢[PRAAx] rowLabelsBelow R (succ m) N)
    (radix : Γ ⊢[PRAAx] le (succ m) T) (target : Γ ⊢[PRAAx] entry R m ≐ u)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x' ≐ qzero)) :
    Γ ⊢[PRAAx] (rawCoefficient E (succ T) (succ m) (x' + pw (succ T) (pairT u m)) ≐
        rawCoefficient E (succ T) m x') ⋏
      (degreeRowProjection (succ T) (x' + pw (succ T) (pairT u m)) N u B ≐ pw B m) := by
  let b := succ T
  let t := coefficientWord E b m x'
  let V := wordCode m t
  let e := termAddress E b m V m
  let k := appendedRank m t
  let W := wordCode (succ m) k
  let P := pw b (pairT u m)
  let L := horizon E b (succ m)
  let L' := horizon E b m
  have word := raw_support E b m x' support
  have ht : Γ ⊢[PRAAx] lt t (count m) := word.andE₂.andE₁
  have address : Γ ⊢[PRAAx] e ≐ x' := word.andE₂.andE₂
  have rank := appended_rank_spec m t ht
  have reads : Γ ⊢[PRAAx] W ≐ insertedWord m m V := rank.andE₂
  have hm : Γ ⊢[PRAAx] lt m (succ m) := Order.lt_succ_of_le (le_refl m)
  have chosen : Γ ⊢[PRAAx] digit (succ m) W m ≐ m := by
    refine Prf.eqTrans ?_ (appended_maximum m V)
    ipra_congr (digit (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl (succ m), reads, .eqRefl m]
  have perm : Γ ⊢[PRAAx] permutationBit (succ m) W ≐ one :=
    (checker_reflection (succ m) W).iffMpr (retained_valid (succ m) k rank.andE₁)
  have degree : Γ ⊢[PRAAx] termAddress E b (succ m) W (succ m) ≐ parentDegree E b m e := by
    refine Prf.eqTrans ?_ (appended_address E b m V)
    ipra_congr (termAddress (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
      [.eqRefl E, .eqRefl b, .eqRefl (succ m), reads, .eqRefl (succ m)]
  have label := restored_label E R m u paired target
  have lifted : Γ ⊢[PRAAx] parentDegree E b m e ≐ x' + P :=
    congrAdd address (congrAp2 powF label (.eqRefl b))
  have parentLe : Γ ⊢[PRAAx] le (parentDegree E b m e) (succ m * L) :=
    le_congr degree (.eqRefl _) (term_address_bound E b (succ m) L W (succ m) (horizon_covers E b (succ m))
      (le_refl _))
  have childLe : Γ ⊢[PRAAx] le e (m * L') := le_congr address.eqSymm (.eqRefl _) word.andE₁
  have ha : Γ ⊢[PRAAx] lt (pairT (entry R m) m) N := row_labels_below_at R (succ m) N m m below hm hm
  have entries : Γ ⊢[PRAAx] entry (polynomialMinor E b (succ m) L) (monus (succ m * L) (parentDegree E b m e)) ≐
      entry (polynomialMinor E b m L') (monus (m * L') e) :=
    minor_coefficient_at_appended_word E R m T N t ht paired distinctRows
      (retained_label_range E R (succ m) N paired below) radix ha
  refine .andI ?_ ?_
  · exact (raw_coefficient_congr E b (.eqRefl (succ m)) lifted.eqSymm).eqTrans
      ((exponent_inside _ _ _ parentLe).eqTrans (entries.eqTrans
        ((exponent_inside _ _ _ childLe).eqSymm.eqTrans (raw_coefficient_congr E b (.eqRefl m) address))))
  · exact (projection_congr b N u B (lifted.eqSymm.eqTrans degree.eqSymm)).eqTrans
      ((address_projection E T (succ m) W N u B (word_label_range E R (succ m) W N paired below) radix).eqTrans
        (word_row_projection_at_selected_column E R (succ m) W m m u B paired distinctRows perm chosen hm
          target))

end Top

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionPivotColumnRaw
