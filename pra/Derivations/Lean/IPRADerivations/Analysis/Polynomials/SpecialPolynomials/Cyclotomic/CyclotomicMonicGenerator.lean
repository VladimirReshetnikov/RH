import IPRADerivations.Foundations.FixedSequence
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalNormalizedRows
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMonicField

/-! # An integral generator for the computed cyclotomic field

Omit the leading one of Φ_P to obtain the scalar coefficient list
used by the monic algorithms. Normalizing that list preserves both
the multiplication matrices and the quotient field property. -/

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length sequence_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr sequence_eq_of_entries)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramMonicLists (tailRows tail_row_lookup subst_tailRows)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow cyclotomic_row_integer)
open CyclotomicRowsIntegerCompanion (integer_row_at integer_rows_count subst_integerRows)
open CyclotomicRowsIntegerScalars (integerEntries integer_entry_at denominator_congr)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMonicReduction (singleton singleton_lookup)
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixAlgebra (matEq)
open RationalMonicDomain (domain)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPolynomialBuffersGaussianEmbedding (normalized)
open RationalReducedComposition (strip subst_strip strip_at normalized_strip_matrix)
open RationalScalarRows (rows subst_rows row_at shaped)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P G : PTm n}

def coefficientList (P : PTm n) := strip (cyclotomicRow P) (phi P)
ipra_subst coefficientList [subst_strip,subst_cyclotomicRow,phi]

private theorem tail_repacked (C : PTm n) :
    let m := pred (length C)
    Γ ⊢[PRAAx] rows (strip (tailRows C) m) m ≐ tailRows C := by
  dsimp only
  apply sequence_eq_of_entries
  ipra_enter [hi] using [subst_rows,subst_strip,subst_tailRows,subst_length,PTm.subst_pred]
  ipra_scope i _ _ shifting [C]
  have e := tail_row_lookup C' i hi
  have v := (strip_at (tailRows C') _ i hi).eqTrans
    ((entry_congr e (.eqRefl zero)).eqTrans (singleton_lookup _))
  refine (row_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ e.eqSymm)
  exact sequence_congr (var 1) (.eqRefl one) v

theorem coefficient_rows (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] rows (coefficientList P) (phi P) ≐ cyclotomicRow P := by
  unfold coefficientList
  ipra_rw [← cyclotomic_degree_phi P hP] using [subst_rows,subst_strip]
  exact tail_repacked (CyclotomicProgramTable.cyclotomicList P)

theorem coefficient_integers (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integerEntries (coefficientList P) (phi P) := by
  have h := integer_rows_count (cyclotomic_degree_phi P hP) (cyclotomic_row_integer P)
  unfold integerEntries
  ipra_enter [hi] with [h] using [subst_coefficientList,subst_integerRows,phi]
  exact (denominator_congr (strip_at _ _ _ hi)).eqTrans
    (integer_entry_at _ _ zero (integer_row_at _ _ _ _ h hi) (le_refl one))

theorem normalized_readback (hP : Γ ⊢[PRAAx] le one P)
    (hg : Γ ⊢[PRAAx] rowShape G (phi P) zero) :
    let m := phi P
    Γ ⊢[PRAAx] matEq (op P G)
      (multiplicationMatrix (rows (normalized (coefficientList P) m) m) G m) m m :=
  op_readback hP (shaped _ _) hg (normalized_strip_matrix _ _)

theorem normalized_domain (hP : Γ ⊢[PRAAx] le one P)
    (field : Γ ⊢[PRAAx] isRatField (baseTable P) (stdCol (phi P) zero) (phi P)) :
    let m := phi P
    Γ ⊢[PRAAx] domain (rows (normalized (coefficientList P) m) m) m :=
  monic_domain hP (sequence_length _ _ _) (shaped _ _) (normalized_strip_matrix _ _) field

#print axioms subst_coefficientList
#print axioms tail_repacked
#print axioms coefficient_rows
#print axioms coefficient_integers
#print axioms normalized_readback
#print axioms normalized_domain

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
