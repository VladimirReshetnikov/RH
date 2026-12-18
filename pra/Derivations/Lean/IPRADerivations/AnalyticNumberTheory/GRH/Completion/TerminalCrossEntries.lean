import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianPolynomialTableBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossSamples

/-! The monic multiplication norm from one polynomial matrix.
The scalar field element is its determinant reduced modulo F.
The only approximation test compares individual entries with the
chosen crossed Gram matrices on the computed root list. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCharacteristicFactorBounds (entryDistances)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den)
open GaussianExactMonicSampleSeparation (sourceRadius subst_sourceRadius bezoutIdentity)
open GaussianPolynomialDeterminant (subst_determinant)
open GaussianPolynomialDeterminantTerms (tableShape subst_tableShape)
open GaussianPolynomialMonicNorm (input)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMonicReduction (subst_reducedQuotient subst_reducedRemainder)
open GaussianRationalVariableHornerBudget (subst_size)
open GaussianScalarDeterminant (evaluatedTable)
open GaussianScalarListedDiagonal (listBody)
open RationalGaussianEmbedding (subst_embed subst_scalarZero)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at subst_sampledValues)
open RationalMonicEmbeddingUniformResidual (rootRows root_row_at subst_rootRows)
open RationalMonicExactEmbeddingCap (polynomial residualNumerator subst_polynomial subst_residualNumerator
  stageBase stageDenominator stage_payments actual_root_rows)
open TerminalCompletionExponential (completionExponent)
open TerminalCrossEmbeddings (observations)
open TerminalCrossEntryBound (cost subst_cost both)
open TerminalCrossProduct (conditions)
open TerminalCrossLower (floors)
open TerminalCrossRemainder (coefficients quotient remainder)
open TerminalRowMinorGram (crossGram)
open TerminalSourceShortNorm (stackedRows)

namespace TerminalCrossEntries

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gram (T c b N k i : PTm n) :=
  let u := entry T i
  let X := stackedRows (fstT u) (fstT (sndT u)) c b N k
  let Y := stackedRows (fstT u) (sndT (sndT u)) c b N k
  crossGram (one : PTm 2) X Y (b*c) k zero

def charge (F m A k d E : PTm n) :=
  TerminalCrossRemainder.error F m A k d (E+cost A k (sourceRadius (polynomial F m))) E

def entries (T c b N k m A X E t : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶
    entryDistances (evaluatedTable (Syn.shift A) (Syn.shift k) (entry (Syn.shift X) (var 0)))
      (gram (Syn.shift T) (Syn.shift c) (Syn.shift b) (Syn.shift N) (Syn.shift k) (var 0))
      (Syn.shift k) (Syn.shift E) (unit (Syn.shift t)))

ipra_subst coefficients [GaussianPolynomialMonicCompanion.subst_values,
  RationalMonicVandermondeResidual.subst_coefficientRows,subst_embed,subst_scalarZero]
ipra_subst quotient [subst_reducedQuotient,subst_determinant,subst_polynomial]
ipra_subst remainder [subst_reducedRemainder,subst_determinant,subst_polynomial]
ipra_subst charge [TerminalCrossRemainder.error,TerminalCrossRemainder.residual,
  subst_residualNumerator,subst_size,subst_quotient,Foundations.SequenceComposition.subst_length,
  GaussianCharacteristicSensitivity.subst_sensitivity,subst_cost,subst_sourceRadius,subst_polynomial]

theorem compare (F G m A k d X D T c b N E t : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients G m ≐ remainder F m A k d)
    (ht : Γ ⊢[PRAAx] le (unit t) D)
    (roots : Γ ⊢[PRAAx] rootRows F m X (sourceRadius (polynomial F m)) (residualNumerator F m) D)
    (h : Γ ⊢[PRAAx] entries T c b N k m A X E t) :
    Γ ⊢[PRAAx] observations T c b N k m (sampledValues G m X) t (charge F m A k d E) := by
  unfold observations
  ipra_enter [hi] with [hm,shape,rem,ht,roots] using [subst_unit,subst_sampledValues,subst_charge,
    subst_tableShape,subst_coefficients,subst_remainder,subst_rootRows,subst_sourceRadius,
    subst_polynomial,subst_residualNumerator]
  ipra_scope i sh Δ shifting [F,G,m,A,k,d,X,t,E]
  have row := root_row_at _ _ _ _ _ _ _ roots hi
  have small := h.allOpen.wk.impE hi
  have cap := both _ _ _ _ _ _ _ row.andE₁ small
  simp only [inst2,listBody,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact distance_congr (sampled_value_at G' m' X' i hi).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (TerminalCrossRemainder.compare F' G' m' A' k' d' _ t' _ _ E' hm shape rem row.andE₁
      (bounded_radius_mono_den (unit_positive _) ht row.andE₂) cap.andE₁ cap.andE₂ small)

theorem allowance (F G P Q m U V K t : PTm n) :
    Γ ⊢[PRAAx] le (unit t) (stageDenominator F G P Q m U V K t) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit t)
    (show Γ ⊢[PRAAx] le one (stageBase F G P Q m U V K) from Order.succ_le_succ (zero_le _)))

end TerminalCrossEntries

namespace TerminalOrbitCeiling.Data

open TerminalCrossEntries (charge entries allowance)

variable {Γ : List (Fm PTm 1)} (z : Data)

def matrixTests (P Q B A k d E T c b N : PTm 1) :=
  let K := charge z.F z.degree A k d E
  entries T c b N k z.degree A (z.sampleRoots P Q B K) E (z.sampleClock B K)

theorem comparisons_of_entries (P Q B A k d E T c b N : PTm 1)
    (hm : Γ ⊢[PRAAx] le one z.degree) (shape : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients z.G z.degree ≐ remainder z.F z.degree A k d)
    (near : Γ ⊢[PRAAx] z.matrixTests P Q B A k d E T c b N) :
    Γ ⊢[PRAAx] z.comparisons P Q B (charge z.F z.degree A k d E) T c b N k := by
  let K := charge z.F z.degree A k d E
  let t := z.sampleClock B K
  have pay := stage_payments (Γ := Γ) z.F z.G P Q z.degree z.top z.bottom K t
  exact TerminalCrossEntries.compare z.F z.G z.degree A k d _ _ T c b N E t hm shape rem
    (allowance z.F z.G P Q z.degree z.top z.bottom K t) (actual_root_rows _ _ _ hm pay.andE₁) near

theorem estimates_of_entries (P Q B A k d E T c b N r : PTm 1) (a e : ZT 1)
    (shape : Γ ⊢[PRAAx] input z.F z.G z.degree zero zero)
    (bezout : Γ ⊢[PRAAx] bezoutIdentity (polynomial z.F z.degree) P Q)
    (matrix : Γ ⊢[PRAAx] tableShape A k d)
    (rem : Γ ⊢[PRAAx] coefficients z.G z.degree ≐ remainder z.F z.degree A k d)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c)
    (hr : Γ ⊢[PRAAx] le r k) (hD : Γ ⊢[PRAAx] le one z.denominator)
    (hv : Γ ⊢[PRAAx] zle (completionExponent k r a e) z.exponent)
    (h : Γ ⊢[PRAAx] conditions T c b N k r z.denominator z.degree a e)
    (near : Γ ⊢[PRAAx] z.matrixTests P Q B A k d E T c b N)
    (hB : Γ ⊢[PRAAx] le one B) (low : Γ ⊢[PRAAx] floors T c b N k z.degree B) :
    Γ ⊢[PRAAx] z.nonzero ⋏ z.determinant := by
  have close := z.comparisons_of_entries P Q B A k d E T c b N shape.andE₁ matrix rem near
  exact .andI
    (z.nonzero_of_embeddings P Q B _ T c b N k r a e shape bezout hb hc hr hD hv h close hB low)
    (z.determinant_of_embeddings P Q B _ T c b N k r a e shape bezout hb hc hr hD hv h close)

#print axioms TerminalCrossEntries.compare
#print axioms estimates_of_entries

end TerminalOrbitCeiling.Data

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
