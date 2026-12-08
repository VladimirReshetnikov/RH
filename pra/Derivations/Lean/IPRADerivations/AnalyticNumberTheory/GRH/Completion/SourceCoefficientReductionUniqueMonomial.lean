import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMember
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueFilling

/-!
# The supported degrees of a coloured filling are monomials in the rows below `q`

`SourceCoefficientReductionUniqueMember.lowDegree b L q e` is the part of the monomial of degree `e` in the rows below
`q` and the columns below `L`. For a filling `F` with `D` columns that is coloured by rows below `q`
(`SourceCoefficientReductionSemiFillingSplits.colouredFilling`), whose heights are at most `L` and add up to at most `T`,
at the radix `succ T`: at every degree `e` with a nonzero coefficient of the polynomial of the first `d ≤ D` columns,

    lowDegree (succ T) L q e ≐ e

(`filling_monomial`). So the degree is determined by its digits at the labels `pairT a k`, `a < q`, `k < L`. The statement
is for arbitrary terms in an arbitrary context.

The proof is the induction on `d` of `SourceCoefficientReductionUniqueFilling`. The degree of no columns is zero. At a
split of a degree with two nonzero factor coefficients the digits add, so the parts add (`low_degree_add`). The degree of
a word of a minor is the sum of the powers of its labels, one label for every column of the block (`word_monomial`).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMonomial

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero qmul subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution
  (exponentCoefficient subst_exponentCoefficient exponent_inside exponent_outside data subst_data)
open LeanProofs.IPRA.Analysis.GaussianRationalDegreeConvolution (degreeTerm)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (zeroTerms sum_zero_of_terms)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit digit_bound)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open SourceCoefficientReductionPivotColumnRaw (rawCoefficient raw_support)
open SourceCoefficientReductionPivotConvolution (filling_coefficient_convolution)
open SourceCoefficientReductionPivotPrefix (columnMinor subst_columnMinor columnDegree subst_columnDegree)
open SourceCoefficientReductionSemiFillingSplits
  (colouredFilling subst_colouredFilling coloured_column_at heightSum subst_heightSum column_height_le)
open SourceCoefficientReductionSemiLowAddress (rowsBelow subst_rowsBelow rows_below_at)
open SourceCoefficientReductionSemiMinor (rows_below_of_colour)
open SourceCoefficientReductionUniqueDigits (split_digit_at address_digit_at address_digit_absent_at)
open SourceCoefficientReductionUniqueMember
open TerminalBorderingSelectedLabel (pairedPrefix subst_pairedPrefix paired_prefix_at)
open TerminalFillingPolynomialMinor
  (termAddress subst_termAddress term_address_zero term_address_succ)
open TerminalFillingPolynomialProduct
  (fillingPolynomial subst_fillingPolynomial fillingHorizon subst_fillingHorizon empty_filling_supported_degree)

open private degreeBody degree_body_at term_inside term_after from
  IPRADerivations.Analysis.Polynomials.Products.Convolution.GaussianRationalDegreeConvolution
open private rowPart lowPart from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionUniqueMember

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem low_degree_congr (b L q : PTm n) {e e' : PTm n} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] lowDegree b L q e ≐ lowDegree b L q e' := by
  ipra_congr (lowDegree (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl b, .eqRefl L, .eqRefl q, h]
    using [subst_lowDegree]

/-! ## Additivity -/

/-- The digits of `x` at the labels of the row `a` and the columns below `L` are the sums of the digits of `i` and
`j`. -/
def rowSplit (b L a x i j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift L) ⟶
    dg (Syn.shift b) (pairT (Syn.shift a) (var 0)) (Syn.shift x) ≐
      dg (Syn.shift b) (pairT (Syn.shift a) (var 0)) (Syn.shift i) +
        dg (Syn.shift b) (pairT (Syn.shift a) (var 0)) (Syn.shift j))

ipra_subst rowSplit [subst_up_shift', subst_lt, PTm.subst_add, dg, pw, subst_ap2, subst_pairT]

theorem row_split_at (b L a x i j k : PTm n) (h : Γ ⊢[PRAAx] rowSplit b L a x i j) (hk : Γ ⊢[PRAAx] lt k L) :
    Γ ⊢[PRAAx] dg b (pairT a k) x ≐ dg b (pairT a k) i + dg b (pairT a k) j := by
  ipra_elim h at k with [hk] using [rowSplit, PTm.subst_add, dg, pw, subst_ap2, subst_pairT]

/-- The condition `rowSplit` for the rows below `q`. -/
def rowsSplit (b L q x i j : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶
    rowSplit (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift x) (Syn.shift i) (Syn.shift j))

ipra_subst rowsSplit [subst_up_shift', subst_lt, subst_rowSplit]

theorem rows_split_at (b L q x i j a : PTm n) (h : Γ ⊢[PRAAx] rowsSplit b L q x i j) (ha : Γ ⊢[PRAAx] lt a q) :
    Γ ⊢[PRAAx] rowSplit b L a x i j := by
  ipra_elim h at a with [ha] using [rowsSplit, subst_rowSplit]

theorem row_degree_zero (b a e : PTm n) : Γ ⊢[PRAAx] rowDegree b zero a e ≐ zero := sum_zero _ _

theorem row_degree_succ (b L a e : PTm n) :
    Γ ⊢[PRAAx] rowDegree b (succ L) a e ≐ rowDegree b L a e + dg b (pairT a L) e * pw b (pairT a L) :=
  (sum_succ' rowPart L (pairT b (pairT a e))).eqTrans (congrAdd (.eqRefl _) (row_part_at b a e L))

private theorem row_add_next (b L a x i j J : PTm n) (h : Γ ⊢[PRAAx] rowSplit b L a x i j) (hJ : Γ ⊢[PRAAx] lt J L)
    (ih : Γ ⊢[PRAAx] rowDegree b J a x ≐ rowDegree b J a i + rowDegree b J a j) :
    Γ ⊢[PRAAx] rowDegree b (succ J) a x ≐ rowDegree b (succ J) a i + rowDegree b (succ J) a j := by
  have sx := row_degree_succ (Γ := Γ) b J a x
  have si := row_degree_succ (Γ := Γ) b J a i
  have sj := row_degree_succ (Γ := Γ) b J a j
  have digits := congrMul (row_split_at b L a x i j J h hJ) (.eqRefl (pw b (pairT a J)))
  ipra_lc natEq sx - natEq si - natEq sj + natEq ih + natEq digits

private theorem row_add (b L a x i j J : PTm n) (h : Γ ⊢[PRAAx] rowSplit b L a x i j) (hJ : Γ ⊢[PRAAx] le J L) :
    Γ ⊢[PRAAx] rowDegree b J a x ≐ rowDegree b J a i + rowDegree b J a j := by
  ipra_qfind_upto J with (rowDegree (Syn.shift b) (var 0) (Syn.shift a) (Syn.shift x) ≐
      rowDegree (Syn.shift b) (var 0) (Syn.shift a) (Syn.shift i) +
        rowDegree (Syn.shift b) (var 0) (Syn.shift a) (Syn.shift j)) (trivial) [subst_rowDegree, PTm.subst_add]
  · exact (row_degree_zero b a x).eqTrans
      ((congrAdd (row_degree_zero b a i) (row_degree_zero b a j)).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih, hlt] with [h, hJ] using [subst_rowSplit, subst_rowDegree, subst_le]
    exact row_add_next _ _ _ _ _ _ (var 0) h (lt_of_lt_of_le hlt hJ) ih

private theorem low_add_next (b L q x i j u : PTm n) (h : Γ ⊢[PRAAx] rowsSplit b L q x i j) (hu : Γ ⊢[PRAAx] lt u q)
    (ih : Γ ⊢[PRAAx] lowDegree b L u x ≐ lowDegree b L u i + lowDegree b L u j) :
    Γ ⊢[PRAAx] lowDegree b L (succ u) x ≐ lowDegree b L (succ u) i + lowDegree b L (succ u) j := by
  have sx := low_degree_succ (Γ := Γ) b L u x
  have si := low_degree_succ (Γ := Γ) b L u i
  have sj := low_degree_succ (Γ := Γ) b L u j
  have row := row_add b L u x i j L (rows_split_at b L q x i j u h hu) (le_refl L)
  ipra_lc natEq sx - natEq si - natEq sj + natEq ih + natEq row

private theorem low_add (b L q x i j u : PTm n) (h : Γ ⊢[PRAAx] rowsSplit b L q x i j) (hu : Γ ⊢[PRAAx] le u q) :
    Γ ⊢[PRAAx] lowDegree b L u x ≐ lowDegree b L u i + lowDegree b L u j := by
  ipra_qfind_upto u with (lowDegree (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift x) ≐
      lowDegree (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift i) +
        lowDegree (Syn.shift b) (Syn.shift L) (var 0) (Syn.shift j)) (trivial) [subst_lowDegree, PTm.subst_add]
  · exact (low_degree_zero b L x).eqTrans
      ((congrAdd (low_degree_zero b L i) (low_degree_zero b L j)).eqTrans (add_zero zero)).eqSymm
  · ipra_step [ih, hlt] with [h, hu] using [subst_rowsSplit, subst_lowDegree, subst_le]
    exact low_add_next _ _ _ _ _ _ (var 0) h (lt_of_lt_of_le hlt hu) ih

/-- If the digits of `x` at the labels of the rows below `q` and the columns below `L` are the sums of the digits of `i`
and `j`, the part of `x` is the sum of the parts of `i` and `j`. -/
theorem low_degree_add (b L q x i j : PTm n) (h : Γ ⊢[PRAAx] rowsSplit b L q x i j) :
    Γ ⊢[PRAAx] lowDegree b L q x ≐ lowDegree b L q i + lowDegree b L q j := low_add b L q x i j q h (le_refl q)

private theorem zero_digit (b l : PTm n) : Γ ⊢[PRAAx] dg b l zero ≐ zero :=
  (congrAp2 remF (quo_zero (pw b l)) (.eqRefl _)).eqTrans (rem_zero _)

theorem low_degree_empty (b L q : PTm n) : Γ ⊢[PRAAx] lowDegree b L q zero ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [ha] using [subst_pairT, ConciseIPRA.PTm.subst_zero]
  refine (low_part_at _ _ _ (var 0)).eqTrans (sum_zero_of_bounded _ _ _ ?_)
  ipra_enter [hk] using [subst_pairT, ConciseIPRA.PTm.subst_zero]
  exact (row_part_at _ _ _ (var 0)).eqTrans (mul_eq_zero_of_left (zero_digit _ _))

/-! ## The sum over the columns first -/

private def cellPart : PTm 3 :=
  dg (fstT (var 2)) (pairT (var 0) (var 1)) (sndT (var 2)) * pw (fstT (var 2)) (pairT (var 0) (var 1))

private theorem cell_part_at (b e a k : PTm n) :
    Γ ⊢[PRAAx] inst3 cellPart a k (pairT b e) ≐ dg b (pairT a k) e * pw b (pairT a k) := by
  simp only [cellPart, inst3, PTm.subst_mul, dg, pw, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ipra_congr (dg (var 0) (pairT (var 1) (var 2)) (var 3) * pw (var 0) (pairT (var 1) (var 2)) : PTm 4)
    with [fst_pair b e, .eqRefl a, .eqRefl k, snd_pair b e] using [PTm.subst_mul, dg, pw, subst_ap2, subst_pairT]

/-- The part of the monomial of degree `e` in the column `k` and the rows below `q`. -/
def columnPart (b q e k : PTm n) : PTm n := ap2 (sumF (colB cellPart)) q (pairT k (pairT b e))

ipra_subst columnPart [subst_ap2, subst_pairT]

private theorem column_term_at (b e a k : PTm n) :
    Γ ⊢[PRAAx] inst2 (colB cellPart) a (pairT k (pairT b e)) ≐ dg b (pairT a k) e * pw b (pairT a k) := by
  rw [inst2_colB]
  exact (congrInst3 cellPart (.eqRefl a) (fst_pair _ _) (snd_pair _ _)).eqTrans (cell_part_at b e a k)

private theorem row_as_cells (b L a e : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB cellPart)) L (pairT a (pairT b e)) ≐ rowDegree b L a e := by
  unfold rowDegree
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_pairT]
  rw [inst2_rowB]
  exact (congrInst3 cellPart (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
    ((cell_part_at _ _ _ (var 0)).eqTrans (row_part_at _ _ _ (var 0)).eqSymm)

private theorem low_as_columns (b L q e : PTm n) :
    Γ ⊢[PRAAx] lowDegree b L q e ≐ ap2 (sumF (pB cellPart)) L (pairT q (pairT b e)) := by
  refine Prf.eqTrans ?_ (fubini cellPart q L (pairT b e))
  unfold lowDegree
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_pairT]
  exact (low_part_at _ _ _ (var 0)).eqTrans ((row_as_cells _ _ (var 0) _).eqSymm.eqTrans (oB_at cellPart (var 0) _ _).eqSymm)

/-! ## The address of a word -/

section Word

variable (E R T m w q : PTm n)

private def labelPower : PTm 2 := pw (fstT (var 1)) (pairT (var 0) (sndT (var 1)))

private theorem label_power_at (b k a : PTm n) :
    Γ ⊢[PRAAx] inst2 labelPower a (pairT b k) ≐ pw b (pairT a k) := by
  simp only [labelPower, inst2, pw, subst_ap2, subst_pairT, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrAp2 powF (congrPairT (.eqRefl a) (snd_pair b k)) (fst_pair b k)

private theorem word_column_term (k a : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (ha : Γ ⊢[PRAAx] lt a q) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] inst2 (colB cellPart) a (pairT k (pairT (succ T) (termAddress E (succ T) m w m))) ≐
      inst2 (dB labelPower) a (pairT (entry R (digit m w k)) (pairT (succ T) k)) := by
  rw [inst2_dB]
  exact (column_term_at _ _ a k).eqTrans
    ((congrMul (address_digit_at E R T m w k q a paired hm rows ha hk) (.eqRefl _)).eqTrans
      (congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl a))
        ((congrInst2 labelPower (.eqRefl a) (snd_pair _ _)).eqTrans (label_power_at (succ T) k a)).eqSymm))

/-- The part of the address of a word in a column `k` of the block is the power of the label of the word in that
column. -/
private theorem word_column (k : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] columnPart (succ T) q (termAddress E (succ T) m w m) k ≐
      pw (succ T) (pairT (entry R (digit m w k)) k) := by
  have terms : Γ ⊢[PRAAx] columnPart (succ T) q (termAddress E (succ T) m w m) k ≐
      ap2 (sumF (dB labelPower)) q (pairT (entry R (digit m w k)) (pairT (succ T) k)) := by
    unfold columnPart
    refine sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [ha] with [paired, hm, rows, hk] using [subst_pairedPrefix, subst_rowsBelow, subst_le, subst_lt,
      subst_pairT, subst_termAddress, subst_entry, subst_digit, ConciseIPRA.PTm.subst_succ]
    exact word_column_term _ _ _ _ _ _ _ (var 0) paired hm rows ha hk
  exact terms.eqTrans ((sum_delta labelPower (rows_below_at R m q _ rows (digit_bound m w k hk))).eqTrans
    (label_power_at (succ T) k _))

private theorem word_column_absent (k : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hk : Γ ⊢[PRAAx] le m k) :
    Γ ⊢[PRAAx] columnPart (succ T) q (termAddress E (succ T) m w m) k ≐ zero := by
  refine sum_zero_of_bounded _ _ _ ?_
  ipra_enter [ha] with [paired, hm, rows, hk] using [subst_pairedPrefix, subst_rowsBelow, subst_le,
    subst_pairT, subst_termAddress, ConciseIPRA.PTm.subst_succ]
  exact (column_term_at _ _ (var 0) _).eqTrans
    (mul_eq_zero_of_left (address_digit_absent_at _ _ _ _ _ _ _ (var 0) paired hm rows ha hk))

private theorem word_prefix_next (J e : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hJ : Γ ⊢[PRAAx] lt J m)
    (he : Γ ⊢[PRAAx] e ≐ termAddress E (succ T) m w m)
    (ih : Γ ⊢[PRAAx] ap2 (sumF (pB cellPart)) J (pairT q (pairT (succ T) e)) ≐ termAddress E (succ T) m w J) :
    Γ ⊢[PRAAx] ap2 (sumF (pB cellPart)) (succ J) (pairT q (pairT (succ T) e)) ≐ termAddress E (succ T) m w (succ J) := by
  have column : Γ ⊢[PRAAx] columnPart (succ T) q e J ≐ pw (succ T) (pairT (entry R (digit m w J)) J) := by
    refine Prf.eqTrans ?_ (word_column E R T m w q J paired hm rows hJ)
    ipra_congr (columnPart (var 0) (var 1) (var 2) (var 3) : PTm 4) with [.eqRefl (succ T), .eqRefl q, he, .eqRefl J]
      using [subst_columnPart]
  have label : Γ ⊢[PRAAx] TerminalFillingPolynomialMinor.exponentAt E (succ T) (digit m w J) J ≐
      pw (succ T) (pairT (entry R (digit m w J)) J) :=
    congrAp2 powF (paired_prefix_at E R m _ J paired (digit_bound m w J hJ) hJ) (.eqRefl _)
  exact (sum_succ' (pB cellPart) J _).eqTrans
    ((congrAdd ih ((pB_at cellPart J q _).eqTrans (column.eqTrans label.eqSymm))).eqTrans
      (term_address_succ E (succ T) m w J).eqSymm)

private theorem word_prefix (J e : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hJ : Γ ⊢[PRAAx] le J m)
    (he : Γ ⊢[PRAAx] e ≐ termAddress E (succ T) m w m) :
    Γ ⊢[PRAAx] ap2 (sumF (pB cellPart)) J (pairT q (pairT (succ T) e)) ≐ termAddress E (succ T) m w J := by
  ipra_qfind_upto J with (ap2 (sumF (pB cellPart)) (var 0)
      (pairT (Syn.shift q) (pairT (succ (Syn.shift T)) (Syn.shift e))) ≐
      termAddress (Syn.shift E) (succ (Syn.shift T)) (Syn.shift m) (Syn.shift w) (var 0))
    (trivial) [subst_ap2, subst_pairT, subst_termAddress]
  · exact (sum_zero _ _).eqTrans (term_address_zero _ _ _ _).eqSymm
  · ipra_step [ih, hlt] with [paired, hm, rows, hJ, he] using [subst_pairedPrefix, subst_rowsBelow, subst_le,
      subst_ap2, subst_pairT, subst_termAddress, ConciseIPRA.PTm.subst_succ]
    exact word_prefix_next _ _ _ _ _ _ (var 0) _ paired hm rows (lt_of_lt_of_le hlt hJ) he ih

/-- The address of a word of a label matrix with rows below `q` and a block of at most `L` columns is its part in the rows
below `q` and the columns below `L`. -/
theorem word_monomial (L : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hL : Γ ⊢[PRAAx] le m L) :
    Γ ⊢[PRAAx] lowDegree (succ T) L q (termAddress E (succ T) m w m) ≐ termAddress E (succ T) m w m := by
  have tail : Γ ⊢[PRAAx] ap2 (sumF (offB (pB cellPart))) (monus L m)
      (pairT m (pairT q (pairT (succ T) (termAddress E (succ T) m w m)))) ≐ zero := by
    refine sum_zero_of_bounded _ _ _ ?_
    ipra_enter [hk] with [paired, hm, rows] using [subst_pairedPrefix, subst_rowsBelow, subst_le,
      subst_pairT, subst_termAddress, ConciseIPRA.PTm.subst_succ]
    exact (inst2_offB_pair (pB cellPart) (var 0) _ _).eqTrans ((pB_at cellPart _ _ _).eqTrans
      (word_column_absent _ _ _ _ _ _ _ paired hm rows (le_add_right _ _)))
  exact (low_as_columns (succ T) L q _).eqTrans
    ((congrAp2 (sumF (pB cellPart)) (eq_add_of_le hL) (.eqRefl _)).eqTrans
      ((sum_split (pB cellPart) m (monus L m) _).eqTrans
        ((congrAdd (word_prefix E R T m w q m _ paired hm rows (le_refl m) (.eqRefl _)) tail).eqTrans (add_zero _))))

/-- The same statement for a degree with a nonzero coefficient in the minor. -/
theorem minor_monomial (L x : PTm n) (paired : Γ ⊢[PRAAx] pairedPrefix E R m) (hm : Γ ⊢[PRAAx] le m T)
    (rows : Γ ⊢[PRAAx] rowsBelow R m q) (hL : Γ ⊢[PRAAx] le m L)
    (support : Γ ⊢[PRAAx] neg (rawCoefficient E (succ T) m x ≐ qzero)) :
    Γ ⊢[PRAAx] lowDegree (succ T) L q x ≐ x := by
  have address := (raw_support E (succ T) m x support).andE₂.andE₂
  exact (low_degree_congr (succ T) L q address.eqSymm).eqTrans
    ((word_monomial E R T m _ q L paired hm rows hL).eqTrans address)

end Word

/-! ## The induction on the columns -/

/-- Every degree `e ≤ N` with a nonzero coefficient of the buffer `X` is its part in the rows below `q` and the columns
below `L`. -/
def monomialRow (X N b L q : PTm n) : Fm PTm n :=
  .all (lt (var 0) (succ (Syn.shift N)) ⟶
    neg (exponentCoefficient (Syn.shift X) (Syn.shift N) (var 0) ≐ qzero) ⟶
    lowDegree (Syn.shift b) (Syn.shift L) (Syn.shift q) (var 0) ≐ var 0)

ipra_subst monomialRow [subst_up_shift', subst_lt, subst_neg, subst_exponentCoefficient, subst_qzero, subst_lowDegree,
  ConciseIPRA.PTm.subst_succ]

theorem monomial_row_at (X N b L q e : PTm n) (h : Γ ⊢[PRAAx] monomialRow X N b L q)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient X N e ≐ qzero)) : Γ ⊢[PRAAx] lowDegree b L q e ≐ e := by
  have he : Γ ⊢[PRAAx] lt e (succ N) :=
    .orE (lt_or_le N e) (.botE _ (.impE hx.wk (exponent_outside X N e Prf.hyp0)))
      (Order.lt_succ_of_le Prf.hyp0)
  ipra_elim h at e with [he, hx] using [monomialRow, subst_neg, subst_exponentCoefficient, subst_qzero,
    subst_lowDegree, ConciseIPRA.PTm.subst_succ]

/-- The heights of the first `D` columns of the filling are at most `L`. -/
def heightsWithin (F D L : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift D) ⟶ le (sndT (entry (Syn.shift F) (var 0))) (Syn.shift L))

ipra_subst heightsWithin [subst_up_shift', subst_lt, subst_le, subst_sndT, subst_entry]

theorem heights_within_at (F D L j : PTm n) (h : Γ ⊢[PRAAx] heightsWithin F D L) (hj : Γ ⊢[PRAAx] lt j D) :
    Γ ⊢[PRAAx] le (sndT (entry F j)) L := by
  ipra_elim h at j with [hj] using [heightsWithin, subst_le, subst_sndT, subst_entry]

section Step

variable (F Rw Rc κs q D T L d x : PTm n)

/-- The polynomial of the first `d` columns satisfies `monomialRow`. -/
def prefixMonomial : Fm PTm n :=
  monomialRow (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) (succ T) L q

ipra_subst prefixMonomial [subst_monomialRow, subst_fillingPolynomial, subst_fillingHorizon,
  ConciseIPRA.PTm.subst_succ]

private theorem split_rows (i : PTm n) (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (hd : Γ ⊢[PRAAx] lt d D) (hi : Γ ⊢[PRAAx] le i x)
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] rowsSplit (succ T) L q x i (monus x i) := by
  unfold rowsSplit rowSplit
  ipra_enter [ha, hk] with [layout, heights, hd, hi, hP, hQ] using [subst_colouredFilling, subst_heightSum,
    subst_le, subst_lt, subst_neg, subst_exponentCoefficient, subst_qzero, subst_fillingPolynomial,
    subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_entry, ConciseIPRA.PTm.subst_succ,
    PTm.subst_monus]
  exact split_digit_at _ _ _ _ _ _ _ _ _ (var 1) _ _ layout heights hd ha hi hP hQ

private theorem split_monomial (i : PTm n) (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (within : Γ ⊢[PRAAx] heightsWithin F D L) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] prefixMonomial F q T L d) (hi : Γ ⊢[PRAAx] le i x)
    (hP : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i ≐
      qzero))
    (hQ : Γ ⊢[PRAAx] neg (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i) ≐ qzero)) :
    Γ ⊢[PRAAx] lowDegree (succ T) L q x ≐ x := by
  have col := coloured_column_at F Rw Rc κs q D d layout hd
  have first := monomial_row_at _ _ _ _ _ i ih hP
  have second := minor_monomial (fstT (entry F d)) (entry Rw d) T (sndT (entry F d)) q L (monus x i) col.andE₁
    (column_height_le F D T d heights hd) (rows_below_of_colour _ _ _ _ _ col.andE₂)
    (heights_within_at F D L d within hd) hQ
  exact (low_degree_add _ _ _ _ _ _ (split_rows F Rw Rc κs q D T L d x i layout heights hd hi hP hQ)).eqTrans
    ((congrAdd first second).eqTrans (eq_add_of_le hi).eqSymm)

private theorem term_zero (i : PTm n) (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (within : Γ ⊢[PRAAx] heightsWithin F D L) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] prefixMonomial F q T L d) (hne : Γ ⊢[PRAAx] neg (lowDegree (succ T) L q x ≐ x))
    (hi : Γ ⊢[PRAAx] le i (fillingHorizon F (succ T) d)) :
    Γ ⊢[PRAAx] degreeTerm (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T))
      (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T)) x i ≐ qzero := by
  refine .orE (lt_or_le x i) (term_after _ _ _ _ x i Prf.hyp0) ?_
  have he : le i x :: Γ ⊢[PRAAx] le i x := Prf.hyp0
  have factor := (term_inside (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T))
      (fillingHorizon F (succ T) d) (columnDegree (entry F d) (succ T)) x i he).eqTrans
    (qmul_congr (exponent_inside (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i hi.wk).eqSymm
      (.eqRefl _))
  refine .orE (eq_or_ne (exponentCoefficient (fillingPolynomial F (succ T) d) (fillingHorizon F (succ T) d) i)
    qzero) ?_ ?_
  · exact factor.wk.eqTrans ((qmul_congr Prf.hyp0 (.eqRefl _)).eqTrans (qmul_zero_left _))
  · refine .orE (eq_or_ne (exponentCoefficient (columnMinor (entry F d) (succ T))
      (columnDegree (entry F d) (succ T)) (monus x i)) qzero) ?_ ?_
    · exact factor.wk.wk.eqTrans ((qmul_congr (.eqRefl _) Prf.hyp0).eqTrans (qmul_zero_right _))
    · exact .botE _ (.impE hne.wk.wk.wk
        (split_monomial F Rw Rc κs q D T L d x i layout.wk.wk.wk heights.wk.wk.wk within.wk.wk.wk hd.wk.wk.wk
          ih.wk.wk.wk he.wk.wk Prf.hyp1 Prf.hyp0))

private theorem coefficient_zero (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (within : Γ ⊢[PRAAx] heightsWithin F D L) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] prefixMonomial F q T L d) (hne : Γ ⊢[PRAAx] neg (lowDegree (succ T) L q x ≐ x)) :
    Γ ⊢[PRAAx] exponentCoefficient (fillingPolynomial F (succ T) (succ d)) (fillingHorizon F (succ T) (succ d))
      x ≐ qzero := by
  refine (filling_coefficient_convolution F (succ T) d x).eqTrans
    (sum_zero_of_terms degreeBody (succ (fillingHorizon F (succ T) d))
      (data (fillingPolynomial F (succ T) d) (columnMinor (entry F d) (succ T)) (fillingHorizon F (succ T) d)
        (columnDegree (entry F d) (succ T)) x) ?_)
  unfold zeroTerms
  ipra_enter [hi] with [layout, heights, within, hd, ih, hne] using [subst_colouredFilling, subst_heightSum,
    subst_heightsWithin, subst_le, subst_lt, subst_neg, subst_prefixMonomial, subst_lowDegree, subst_data,
    subst_fillingPolynomial, subst_fillingHorizon, subst_columnMinor, subst_columnDegree, subst_entry,
    ConciseIPRA.PTm.subst_succ]
  exact (degree_body_at _ _ _ _ _ (var 0)).eqTrans
    (term_zero _ _ _ _ _ _ _ _ _ _ (var 0) layout heights within hd ih hne (Order.le_of_lt_succ hi))

private theorem step_at (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D)
    (heights : Γ ⊢[PRAAx] le (heightSum F D) T) (within : Γ ⊢[PRAAx] heightsWithin F D L) (hd : Γ ⊢[PRAAx] lt d D)
    (ih : Γ ⊢[PRAAx] prefixMonomial F q T L d)
    (hx : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) (succ d))
      (fillingHorizon F (succ T) (succ d)) x ≐ qzero)) : Γ ⊢[PRAAx] lowDegree (succ T) L q x ≐ x :=
  .orE (eq_or_ne (lowDegree (succ T) L q x) x) Prf.hyp0
    (.botE _ (.impE hx.wk
      (coefficient_zero F Rw Rc κs q D T L d x layout.wk heights.wk within.wk hd.wk ih.wk Prf.hyp0)))

end Step

/-- The invariant at the prefix `d`. -/
def monomialInvariant (F q D T L d : PTm n) : Fm PTm n := le d D ⟶ prefixMonomial F q T L d

ipra_subst monomialInvariant [subst_le, subst_prefixMonomial]

private def invariantSyntax (F q D T L d : PTm n) : BFm n :=
  .imp (.le d D)
    (.all (succ (fillingHorizon F (succ T) d))
      (.imp
        (.not (.eq (exponentCoefficient (Syn.shift (fillingPolynomial F (succ T) d))
          (Syn.shift (fillingHorizon F (succ T) d)) (var 0)) qzero))
        (.eq (lowDegree (Syn.shift (succ T)) (Syn.shift L) (Syn.shift q) (var 0)) (var 0))))

private theorem invariant_formula (F q D T L d : PTm n) :
    formula (invariantSyntax F q D T L d) = monomialInvariant F q D T L d := rfl

private theorem base_invariant (F q D T L : PTm n) : Γ ⊢[PRAAx] monomialInvariant F q D T L zero := by
  unfold monomialInvariant prefixMonomial monomialRow
  refine .impI ?_
  ipra_enter [he, hx] using [subst_neg, subst_exponentCoefficient, subst_qzero, subst_lowDegree,
    subst_fillingPolynomial, subst_fillingHorizon, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
  have degree := empty_filling_supported_degree _ _ (var 0) hx
  exact (low_degree_congr _ _ _ degree).eqTrans ((low_degree_empty _ _ _).eqTrans degree.eqSymm)

private theorem next_invariant (F Rw Rc κs q D T L d : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (within : Γ ⊢[PRAAx] heightsWithin F D L) (ih : Γ ⊢[PRAAx] monomialInvariant F q D T L d) :
    Γ ⊢[PRAAx] monomialInvariant F q D T L (succ d) := by
  unfold monomialInvariant
  refine .impI ?_
  have hd : le (succ d) D :: Γ ⊢[PRAAx] lt d D := Prf.hyp0
  have prev : le (succ d) D :: Γ ⊢[PRAAx] prefixMonomial F q T L d := Prf.impE ih.wk (le_of_lt hd)
  have layout' : le (succ d) D :: Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D := layout.wk
  have heights' : le (succ d) D :: Γ ⊢[PRAAx] le (heightSum F D) T := heights.wk
  have within' : le (succ d) D :: Γ ⊢[PRAAx] heightsWithin F D L := within.wk
  unfold prefixMonomial monomialRow
  ipra_enter [he, hx] with [layout', heights', within', hd, prev] using [subst_colouredFilling, subst_heightSum,
    subst_heightsWithin, subst_le, subst_lt, subst_neg, subst_prefixMonomial, subst_exponentCoefficient, subst_qzero,
    subst_lowDegree, subst_fillingPolynomial, subst_fillingHorizon, ConciseIPRA.PTm.subst_succ]
  exact step_at _ _ _ _ _ _ _ _ _ (var 0) layout' heights' within' hd prev hx

/-- For a filling coloured by rows below `q`, whose heights are at most `L` and add up to at most `T`, at the radix
`succ T`: every degree with a nonzero coefficient of the polynomial of the first `d ≤ D` columns is its part in the rows
below `q` and the columns below `L`. -/
theorem filling_monomial (F Rw Rc κs q D T L d e : PTm n)
    (layout : Γ ⊢[PRAAx] colouredFilling F Rw Rc κs q D) (heights : Γ ⊢[PRAAx] le (heightSum F D) T)
    (within : Γ ⊢[PRAAx] heightsWithin F D L) (hd : Γ ⊢[PRAAx] le d D)
    (support : Γ ⊢[PRAAx] neg (exponentCoefficient (fillingPolynomial F (succ T) d)
      (fillingHorizon F (succ T) d) e ≐ qzero)) : Γ ⊢[PRAAx] lowDegree (succ T) L q e ≐ e := by
  let P : Fm PTm (n + 1) := monomialInvariant (Syn.shift F) (Syn.shift q) (Syn.shift D) (Syn.shift T) (Syn.shift L)
    (var 0)
  have h0 : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simpa only [P, subst_monomialInvariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using
      base_invariant F q D T L
  have step : Γ ⊢[PRAAx] .all (P ⟶ P.subst (repl (succ (var 0)))) := by
    simp only [P, subst_monomialInvariant, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    ipra_enter [ih] with [layout, heights, within] using [subst_colouredFilling, subst_heightSum, subst_heightsWithin,
      subst_le]
    exact next_invariant _ _ _ _ _ _ _ _ (var 0) layout heights within ih
  have all : Γ ⊢[PRAAx] .all P := induction_of_formula _ (invariant_formula _ _ _ _ _ _) h0 (step1_of_all step)
  have law : Γ ⊢[PRAAx] monomialInvariant F q D T L d := by
    simpa only [P, subst_monomialInvariant, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE d
  exact monomial_row_at _ _ _ _ _ e (Prf.impE law hd) support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionUniqueMonomial
