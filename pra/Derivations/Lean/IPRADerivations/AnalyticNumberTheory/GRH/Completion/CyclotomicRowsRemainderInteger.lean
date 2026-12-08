import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalPolynomialMonicHornerReductionGaussianEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicRowsIntegerCompanion

/-!
# The rational monic Horner remainder of integer rows is integral

Notation as in `CyclotomicRowsIntegerCompanion`: a row list `F` of `m` rows of length `c+1`
stands for the monic polynomial `Y^m + F_0·Y^(m−1) + … + F_(m−1)` over `ℚ[X]`; `integerRows F m c`
says that all its coefficients have denominator one. The rational Horner remainder
(`RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder F E m a c N`) reads the `N+1`
rows of `E` and keeps a remainder of `Y`-degree `< m`; each step is a rational companion step
followed by the injection of the next row of `E` at constant `Y`.

Proved, for arbitrary terms:

* `constant_row_integer`, `inject_integer`: the constant injection preserves integer rows;
* `stage_integer`: every stage of the fold of integer rows modulo a monic integer `F` consists
  of integer rows (bounded-formula induction);
* `remainder_integer`, `remainder_row_shape`: for rows of `X`-degree zero, the remainder is a row
  list of `m` integer rows of length one.

Hypotheses: `1 ≤ m`, the row shapes, and the integrality of the rows of `F` and of `E`. Nothing
else is assumed.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsRemainderInteger

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (denominatorOf)
open GaussianPolynomialMonicCompanion (rowShape row_shape_at)
open RationalPolynomialMonicCompanionGaussianEmbedding (normalizedRow companion)
open RationalPolynomialConstantInjectionGaussianEmbedding (inject constantRow constant_last
  constant_other coefficient_lookup)
open RationalPolynomialMonicHornerReductionGaussianEmbedding (stage stage_zero stage_succ
  stage_computed_shape zeroRows zero_rows_lookup remainder input width)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open CyclotomicRowsIntegerScalars
open CyclotomicRowsIntegerCompanion

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The constant injection -/

theorem constant_row_integer (C m a d r s : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ a)
    (iC : Γ ⊢[PRAAx] integerEntries C (succ a)) (hs : Γ ⊢[PRAAx] le s (a+d)) :
    Γ ⊢[PRAAx] denominatorOf (entry (constantRow C m a d r) s) ≐ one := by
  have below : Γ ⊢[PRAAx] lt s (succ (a+d)) := (succ_monus_succ _ _).eqTrans hs
  have range : Γ ⊢[PRAAx] lt s (d+succ a) :=
    lt_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] succ (a+d) ≐ d+succ a) below
  refine .orE (eq_or_ne (succ r) m) ?_ ?_
  · exact (denominator_congr (entry_congr (constant_last _ _ _ _ _ Prf.hyp0) (.eqRefl _))).eqTrans
      (pad_integer (normalizedRow C) (succ a) d s
        ((RationalPolynomialMonicCompanionGaussianEmbedding.normalized_length C).eqTrans hC.wk)
        (normalized_integer C (succ a) hC.wk iC.wk) range.wk)
  · exact (denominator_congr (entry_congr (constant_other _ _ _ _ _ Prf.hyp0) (.eqRefl _))).eqTrans
      (integer_entry_at _ _ _ (zeros_integer (succ (a+d))) below.wk)

/-- The constant injection of an integer row into integer rows gives integer rows. -/
theorem inject_integer (G C m a d : PTm n) (iG : Γ ⊢[PRAAx] integerRows G m (a+d))
    (hC : Γ ⊢[PRAAx] length C ≐ succ a) (iC : Γ ⊢[PRAAx] integerEntries C (succ a)) :
    Γ ⊢[PRAAx] integerRows (inject G C m a d) m (a+d) := by
  unfold integerRows integerEntries
  ipra_enter [hr, hs] with [iG, hC, iC]
  have hs' := (succ_monus_succ _ _).eqSymm.eqTrans hs
  exact (denominator_congr (coefficient_lookup _ _ _ _ _ _ _ hr hs')).eqTrans
    (integer_add _ _ (integer_entry_at _ _ _ (integer_row_at _ _ _ _ iG hr) hs)
      (constant_row_integer _ _ _ _ _ _ hC iC hs'))

/-! ### The fold -/

theorem zero_rows_integer (m a : PTm n) : Γ ⊢[PRAAx] integerRows (zeroRows m a) m a := by
  unfold integerRows
  ipra_enter [hr]
  exact entries_congr (zero_rows_lookup _ _ _ hr).eqSymm (.eqRefl _) (zeros_integer _)

/-- The invariant of the fold. -/
def stageRows (F E m a c L j : PTm n) : Fm PTm n :=
  le j L ⟶ integerRows (stage F E m a c j) m (width a c j)
ipra_subst stageRows

def stageRowsSyntax (F E m a c L j : PTm n) : BFm n :=
  .imp (BFm.le j L) (integerRowsSyntax (stage F E m a c j) m (width a c j))
theorem stage_rows_formula (F E m a c L j : PTm n) :
    formula (stageRowsSyntax F E m a c L j) = stageRows F E m a c L j := rfl

theorem stage_rows_base (F E m a c L : PTm n) : Γ ⊢[PRAAx] stageRows F E m a c L zero :=
  .impI (rows_congr (stage_zero _ _ _ _ _).eqSymm (by unfold width; ipra_ring) (zero_rows_integer _ _))

theorem stage_rows_step (F E m a c L j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hE : Γ ⊢[PRAAx] rowShape E L a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (iE : Γ ⊢[PRAAx] integerRows E L a)
    (ih : Γ ⊢[PRAAx] stageRows F E m a c L j) : Γ ⊢[PRAAx] stageRows F E m a c L (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) L :: Γ
  have prev : Δ ⊢[PRAAx] integerRows (stage F E m a c j) m (width a c j) :=
    .impE ih.wk (le_trans (le_succ_self _) Prf.hyp0)
  have comp := companion_integer F (stage F E m a c j) m (width a c j) c hm.wk hF.wk
    (stage_computed_shape _ _ _ _ _ _) iF.wk prev
  have comp' : Δ ⊢[PRAAx] integerRows (companion F (stage F E m a c j) m (width a c j) c) m
      (a+succ j*c) :=
    rows_congr (.eqRefl _) (by unfold width; ipra_ring) comp
  have hEj : Δ ⊢[PRAAx] length (entry E j) ≐ succ a := row_shape_at E L a j hE.wk Prf.hyp0
  have iEj : Δ ⊢[PRAAx] integerEntries (entry E j) (succ a) := integer_row_at E L a j iE.wk Prf.hyp0
  have inj := inject_integer _ (entry E j) m a (succ j*c) comp' hEj iEj
  exact rows_congr (stage_succ _ _ _ _ _ _).eqSymm (.eqRefl _) inj

/-- Every stage of the fold of integer rows modulo a monic integer row list is integral. -/
theorem stage_integer (F E m a c L j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m c) (hE : Γ ⊢[PRAAx] rowShape E L a)
    (iF : Γ ⊢[PRAAx] integerRows F m c) (iE : Γ ⊢[PRAAx] integerRows E L a)
    (hj : Γ ⊢[PRAAx] le j L) :
    Γ ⊢[PRAAx] integerRows (stage F E m a c j) m (width a c j) := by
  have ms : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift m) := by
    simpa [Fm.shift,Syn.shift,one] using hm.shift
  have fs : Γ.map Fm.shift ⊢[PRAAx] rowShape (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [Fm.shift,GaussianPolynomialMonicCompanion.subst_rowShape,Syn.shift] using hF.shift
  have es : Γ.map Fm.shift ⊢[PRAAx] rowShape (Syn.shift E) (Syn.shift L) (Syn.shift a) := by
    simpa only [Fm.shift,GaussianPolynomialMonicCompanion.subst_rowShape,Syn.shift] using hE.shift
  have iFs : Γ.map Fm.shift ⊢[PRAAx] integerRows (Syn.shift F) (Syn.shift m) (Syn.shift c) := by
    simpa only [Fm.shift,subst_integerRows,Syn.shift] using iF.shift
  have iEs : Γ.map Fm.shift ⊢[PRAAx] integerRows (Syn.shift E) (Syn.shift L) (Syn.shift a) := by
    simpa only [Fm.shift,subst_integerRows,Syn.shift] using iE.shift
  let S := stageRowsSyntax (Syn.shift F) (Syn.shift E) (Syn.shift m) (Syn.shift a) (Syn.shift c)
    (Syn.shift L) (var 0)
  have all : Γ ⊢[PRAAx] .all (stageRows (Syn.shift F) (Syn.shift E) (Syn.shift m) (Syn.shift a)
      (Syn.shift c) (Syn.shift L) (var 0)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,stage_rows_formula,subst_stageRows,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact stage_rows_base F E m a c L
    · simp only [S,stage_rows_formula,subst_stageRows,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      exact stage_rows_step _ _ _ _ _ _ _ ms.wk fs.wk es.wk iFs.wk iEs.wk Prf.hyp0
  have at_j : Γ ⊢[PRAAx] stageRows F E m a c L j := by
    ipra_elim all at j using [subst_stageRows]
  exact .impE at_j hj

/-! ### The remainder of rows of `X`-degree zero -/

theorem remainder_row_shape (F E m N : PTm n) :
    Γ ⊢[PRAAx] rowShape (remainder F E m zero zero N) m zero :=
  RationalPolynomialMonicHornerReductionGaussianEmbedding.row_shape_congr (.eqRefl _) (.eqRefl _)
    (by unfold width; ipra_ring)
    (RationalPolynomialMonicHornerReductionGaussianEmbedding.remainder_computed_shape _ _ _ _ _ _)

/-- **The remainder of integer rows modulo a monic integer row list consists of integers.** -/
theorem remainder_integer (F E m N : PTm n) (h : Γ ⊢[PRAAx] input F E m zero zero N)
    (iF : Γ ⊢[PRAAx] integerRows F m zero) (iE : Γ ⊢[PRAAx] integerRows E (succ N) zero) :
    Γ ⊢[PRAAx] integerRows (remainder F E m zero zero N) m zero :=
  rows_congr (.eqRefl _) (by unfold width; ipra_ring)
    (stage_integer F E m zero zero (succ N) (succ N) (Prf.andE₁ h)
      (Prf.andE₁ (Prf.andE₂ (Prf.andE₂ h))) (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ (Prf.andE₂ h))))
      iF iE (le_refl _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsRemainderInteger
