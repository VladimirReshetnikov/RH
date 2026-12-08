import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicScalarNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerScalars
import IPRADerivations.Foundations.BoundedSyntaxInduction

/-!
# The multiplication matrix of integer rows modulo a monic integer row is an integer matrix

Notation: a row list `F` of `m` rows, each a rational coefficient list of length `c+1`, stands
for the monic polynomial `Y^m + F_0·Y^(m−1) + … + F_(m−1)` over `ℚ[X]`; a row list `G` of `m`
rows of length `a+1` stands for `G_0·Y^(m−1) + … + G_(m−1)`. `integerRows F m c` says that every
coefficient of every row has denominator one.

Proved:

* `companion_integer`: the rational companion step `G ↦ Y·G mod F`
  (`RationalPolynomialMonicCompanionGaussianEmbedding.companion`) maps integer rows to integer
  rows, for a monic integer `F`;
* `stage_integer`: every column `Y^j·G mod F` of the rational multiplication table
  (`RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage`) consists of integer rows; the
  induction on `j` runs through the bounded-formula compiler;
* `multiplication_matrix_integer`: for rows of `X`-degree zero,
  `integerMatrix (multiplicationMatrix F G m) m`. This is the integrality hypothesis of
  `FinalLevelDifferentNorm.discriminant_of_cofactor_remainder`, now derived from the integrality
  of the two row lists.

Hypotheses that remain in `multiplication_matrix_integer`: `1 ≤ m`, the two row shapes and the
integrality of the rows of `F` and of `G`. No hypothesis on the matrix itself.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow)
open RationalMonicScalarNorm (multiplicationMatrix multiplication_matrix_entry)
open RationalPolynomialBuffersGaussianEmbedding (zeros zeros_lookup scaled_lookup leftPad pad_lookup
  pad_coefficient_before pad_coefficient_after pad_tail_range)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalizedRow nextRow topRow productRow
  shiftedRow outputRow companion next_inside next_outside next_length difference_lookup
  companion_lookup)
open RationalPolynomialMultiplicationMatrixGaussianEmbedding (normalizedRows normalized_rows_lookup
  stage stage_zero stage_succ bound)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at)
open GaussianPolynomialMultiplicationMatrix (bound_zero bound_succ slot slot_range)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open CyclotomicRowsIntegerScalars

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Row lists of integers -/

/-- Every one of the first `c+1` coefficients of each of the first `m` rows is an integer. -/
def integerRows (F m c : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integerEntries (entry (Syn.shift F) (var 0)) (succ (Syn.shift c)))

ipra_subst integerRows [Syn.subst_shift, Syn.shift_subst]

theorem integer_row_at (F m c r : PTm n) (h : Γ ⊢[PRAAx] integerRows F m c)
    (hr : Γ ⊢[PRAAx] lt r m) : Γ ⊢[PRAAx] integerEntries (entry F r) (succ c) := by
  have rule : Γ ⊢[PRAAx] lt r m ⟶ integerEntries (entry F r) (succ c) := by
    simpa [integerRows] using h.allE r
  exact .impE rule hr

theorem rows_congr {F F' m b b' : PTm n} (hF : Γ ⊢[PRAAx] F ≐ F') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] integerRows F m b) : Γ ⊢[PRAAx] integerRows F' m b' := by
  have out := Prf.eqSubst (Γ := Γ) (integerRows (var 0) (var 1) (var 2) : Fm PTm 3)
    ![F,m,b] ![F',m,b'] (fun i => by fin_cases i; exact hF; exact .eqRefl _; exact hb)
    (by simpa using h)
  simpa using out

def integerEntriesSyntax (C L : PTm n) : BFm n :=
  .all L (.eq (denominatorOf (entry (Syn.shift C) (var 0))) one)
def integerRowsSyntax (F m c : PTm n) : BFm n :=
  .all m (integerEntriesSyntax (entry (Syn.shift F) (var 0)) (succ (Syn.shift c)))
theorem integer_rows_formula (F m c : PTm n) :
    formula (integerRowsSyntax F m c) = integerRows F m c := rfl

/-! ### The buffers of the companion step -/

theorem zeros_integer (L : PTm n) : Γ ⊢[PRAAx] integerEntries (zeros L) L := by
  ipra_enter [hi]
  exact (denominator_congr (zeros_lookup _ _ hi)).eqTrans integer_zero

theorem normalized_integer (C L : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hC : Γ ⊢[PRAAx] integerEntries C L) : Γ ⊢[PRAAx] integerEntries (normalizedRow C) L := by
  ipra_enter [hi] with [hL, hC]
  exact (denominator_congr (scaled_lookup _ _ _ (lt_congr (.eqRefl _) hL.eqSymm hi))).eqTrans
    (integer_multiply _ _ integer_one (integer_entry_at _ _ _ hC hi))

theorem pad_integer (C L t i : PTm n) (hL : Γ ⊢[PRAAx] length C ≐ L)
    (hC : Γ ⊢[PRAAx] integerEntries C L) (hi : Γ ⊢[PRAAx] lt i (t+L)) :
    Γ ⊢[PRAAx] denominatorOf (entry (leftPad C t) i) ≐ one := by
  have range : Γ ⊢[PRAAx] lt i (t+length C) :=
    lt_congr (.eqRefl _) (congrAdd (.eqRefl t) hL).eqSymm hi
  refine (denominator_congr (pad_lookup C t i range)).eqTrans ?_
  refine .orE (lt_or_le i t) ?_ ?_
  · exact (denominator_congr (pad_coefficient_before C t i Prf.hyp0)).eqTrans integer_zero
  · exact (denominator_congr (pad_coefficient_after C t i Prf.hyp0)).eqTrans
      (integer_entry_at C L _ hC.wk
        (lt_congr (.eqRefl _) hL.wk (pad_tail_range C t i Prf.hyp0 range.wk)))

theorem next_row_integer (G m a r : PTm n) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iG : Γ ⊢[PRAAx] integerRows G m a) : Γ ⊢[PRAAx] integerEntries (nextRow G m a r) (succ a) := by
  refine .orE (lt_or_le (succ r) m) ?_ ?_
  · exact entries_congr (next_inside G m a r Prf.hyp0).eqSymm (.eqRefl _)
      (normalized_integer _ _ (row_shape_at _ _ _ _ hG.wk Prf.hyp0)
        (integer_row_at _ _ _ _ iG.wk Prf.hyp0))
  · exact entries_congr (next_outside G m a r Prf.hyp0).eqSymm (.eqRefl _) (zeros_integer (succ a))

/-! ### The companion step -/

theorem output_entry_integer (F G m a c r s : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (iG : Γ ⊢[PRAAx] integerRows G m a)
    (hr : Γ ⊢[PRAAx] lt r m) (hs : Γ ⊢[PRAAx] le s (a+c)) :
    Γ ⊢[PRAAx] denominatorOf (entry (outputRow F G m a c r) s) ≐ one := by
  have top : Γ ⊢[PRAAx] integerEntries (topRow G) (succ a) :=
    normalized_integer _ _ (row_shape_at G m a zero hG hm) (integer_row_at G m a zero iG hm)
  have factor : Γ ⊢[PRAAx] integerEntries (normalizedRow (entry F r)) (succ c) :=
    normalized_integer _ _ (row_shape_at F m c r hF hr) (integer_row_at F m c r iF hr)
  have prod : Γ ⊢[PRAAx] denominatorOf (entry (productRow F G a c r) s) ≐ one :=
    product_integer _ _ a c s top factor hs
  have range : Γ ⊢[PRAAx] lt s (c+succ a) :=
    le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ (a+c) ≐ c+succ a)
      ((succ_monus_succ _ _).eqTrans hs)
  have shifted : Γ ⊢[PRAAx] denominatorOf (entry (shiftedRow G m a c r) s) ≐ one :=
    pad_integer (nextRow G m a r) (succ a) c s (next_length G m a r hG)
      (next_row_integer G m a r hG iG) range
  exact (denominator_congr (difference_lookup _ _ _ s ((succ_monus_succ _ _).eqTrans hs))).eqTrans
    (integer_add _ _ shifted (integer_negative _ prod))

/-- The rational companion step preserves integer rows. -/
theorem companion_integer (F G m a c : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (iG : Γ ⊢[PRAAx] integerRows G m a) :
    Γ ⊢[PRAAx] integerRows (companion F G m a c) m (a+c) := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs] with [hm, hF, hG, iF, iG]
  exact (denominator_congr (entry_congr (companion_lookup _ _ _ _ _ _ hr) (.eqRefl _))).eqTrans
    (output_entry_integer _ _ _ _ _ _ _ hm hF hG iF iG hr ((succ_monus_succ _ _).eqSymm.eqTrans hs))

/-! ### The columns of the multiplication table -/

theorem normalized_rows_integer (G m a : PTm n) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iG : Γ ⊢[PRAAx] integerRows G m a) : Γ ⊢[PRAAx] integerRows (normalizedRows G m) m a := by
  ipra_enter [hr] with [hG, iG]
  exact entries_congr (normalized_rows_lookup _ _ (var 0) hr).eqSymm (.eqRefl _)
    (normalized_integer _ _ (row_shape_at _ _ _ _ hG hr) (integer_row_at _ _ _ _ iG hr))

/-- The invariant of the column recursion. -/
def stageRows (F G m a c j : PTm n) : Fm PTm n := integerRows (stage F G m a c j) m (bound a c j)
ipra_subst stageRows

def stageRowsSyntax (F G m a c j : PTm n) : BFm n :=
  integerRowsSyntax (stage F G m a c j) m (bound a c j)
theorem stage_rows_formula (F G m a c j : PTm n) :
    formula (stageRowsSyntax F G m a c j) = stageRows F G m a c j := rfl

theorem stage_rows_base (F G m a c : PTm n) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iG : Γ ⊢[PRAAx] integerRows G m a) : Γ ⊢[PRAAx] stageRows F G m a c zero :=
  rows_congr (stage_zero F G m a c).eqSymm (bound_zero a c).eqSymm (normalized_rows_integer G m a hG iG)

theorem stage_rows_step (F G m a c j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (ih : Γ ⊢[PRAAx] stageRows F G m a c j) :
    Γ ⊢[PRAAx] stageRows F G m a c (succ j) :=
  rows_congr (stage_succ F G m a c j).eqSymm (bound_succ a c j).eqSymm
    (companion_integer F (stage F G m a c j) m (bound a c j) c hm hF
      (RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage_shape F G m a c j hm hF hG) iF ih)

/-- Every column of the rational multiplication table of integer rows consists of integer rows. -/
theorem stage_integer (F G m a c j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hG : Γ ⊢[PRAAx] rowShape G m a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (iG : Γ ⊢[PRAAx] integerRows G m a) :
    Γ ⊢[PRAAx] integerRows (stage F G m a c j) m (bound a c j) := by
  have ms : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift m) := by
    simpa [Fm.shift,Syn.shift,one] using hm.shift
  have fs : Γ.map Fm.shift ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [Fm.shift,GaussianPolynomialMonicCompanion.subst_rowShape,Syn.shift] using hF.shift
  have gs : Γ.map Fm.shift ⊢[PRAAx] rowShape (Syn.shift G) (Syn.shift m) (Syn.shift a) := by
    simpa only [Fm.shift,GaussianPolynomialMonicCompanion.subst_rowShape,Syn.shift] using hG.shift
  have iFs : Γ.map Fm.shift ⊢[PRAAx] integerRows (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [Fm.shift,subst_integerRows,Syn.shift] using iF.shift
  let S := stageRowsSyntax (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a) (Syn.shift c) (var 0)
  have all : Γ ⊢[PRAAx] .all (stageRows (Syn.shift F) (Syn.shift G) (Syn.shift m) (Syn.shift a)
      (Syn.shift c) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,stage_rows_formula,subst_stageRows,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact stage_rows_base F G m a c hG iG
    · simp only [S,stage_rows_formula,subst_stageRows,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      exact stage_rows_step _ _ _ _ _ _ ms.wk fs.wk gs.wk iFs.wk Prf.hyp0
  have at_j : Γ ⊢[PRAAx] stageRows F G m a c j := by
    ipra_elim all at j using [subst_stageRows]
  exact at_j

/-! ### The scalar multiplication matrix -/

/-- **The multiplication matrix of an integer row list modulo a monic integer row list is an
integer matrix.** -/
theorem multiplication_matrix_integer (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (iF : Γ ⊢[PRAAx] integerRows F m zero) (iG : Γ ⊢[PRAAx] integerRows G m zero) :
    Γ ⊢[PRAAx] integerMatrix (multiplicationMatrix F G m) m := by
  unfold integerMatrix integerRow
  ipra_enter [hr, hj] with [hm, hF, hG, iF, iG]
    using [ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]
  have rows := stage_integer _ _ _ zero zero (var 0) hm hF hG iF iG
  have sr := slot_range _ (var 1) hr
  exact (denominator_congr (multiplication_matrix_entry _ _ _ (var 1) (var 0) hr hj)).eqTrans
    (evaluate_integer _ scalarZero _
      (row_shape_at _ _ _ _
        (RationalPolynomialMultiplicationMatrixGaussianEmbedding.stage_shape _ _ _ zero zero (var 0)
          hm hF hG) sr)
      (integer_row_at _ _ _ _ rows sr) integer_zero)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsIntegerCompanion
