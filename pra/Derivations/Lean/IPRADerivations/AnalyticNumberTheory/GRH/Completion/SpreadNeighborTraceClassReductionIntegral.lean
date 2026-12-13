import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReductionInteger

/-! The complete rectangular reduction array consists of signed integers.
The induction uses the companion recurrence for every exponent, not
only the columns lying in the first period. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (qadd qmul qzero canonical evaluate)
open GaussianPolynomialMonicCompanion (rowShape values values_length monicValues)
open GaussianMonicCyclicBasis (orbit subst_orbit orbit_basis orbit_zero orbit_succ basis)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_pred)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianBalancedRadiusSyntax (coefficient)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow)
open CenteredGeometricPrimeModelGuard (totient_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j k r : PTm n}

open GaussianTranslatedNonconstant (recode_eq recode_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalMetric (qnegative qsub)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_one signed_neg recode_code)
open RationalIntegerNormalization (integerCode normalize_integer)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadNeighborIntegral (integer subst_integer)
open SpreadNeighborNumerator (integer_of_signed)
open SpreadNeighborDiscriminantScalar (integer_signed)
open CyclotomicRowsIntegerCompanion (integer_row_at)
open CyclotomicRowsIntegerScalars (integer_entry_at)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)

open GaussianRationalLinearProduct (padded padded_inside padded_outside)
open GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)

def integral (C m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ integer (entry (Syn.shift C) (var 0)))

private def syntaxOf (C m : PTm n) : BFm n :=
  let u := recode (entry (Syn.shift C) (var 0))
  let a := fstT (fstT u)
  .all m (.eq u (signed (fstT a) (sndT a)))

ipra_subst integral [Syn.subst_shift,Syn.shift_subst,subst_integer,subst_entry]

theorem get {C m : PTm n} (h : Γ ⊢[PRAAx] integral C m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] integer (entry C i) := by
  ipra_elim h at i with [hi] using [integral,subst_integer,subst_entry]

theorem pad {C m : PTm n} (h : Γ ⊢[PRAAx] integral C m) (i : PTm n) :
    Γ ⊢[PRAAx] integer (padded C m i) := by
  ipra_rcases lt_or_le i m as hi | hi with [h]
  · exact transport (padded_inside _ _ _ hi) (get h hi)
  · exact transport ((padded_outside _ _ _ hi).eqTrans signed_zero.eqSymm) (integer_signed _ _)

theorem initial (q : PTm n) : Γ ⊢[PRAAx] integral (powers q zero) (phi q) := by
  unfold integral
  ipra_enter [hi] using [subst_powers,subst_integer,subst_entry,phi]
  refine transport (orbit_zero _ _ _ _ _ hi) ?_
  ipra_scope i sh Δ
  unfold basis
  ipra_rcases eq_or_ne (i+succ zero) (phi (sh q)) as e | e
  · exact transport ((delta_equal _ _ e).eqTrans signed_one.eqSymm) (integer_signed _ _)
  · exact transport ((delta_unequal _ _ e).eqTrans signed_zero.eqSymm) (integer_signed _ _)

theorem advance (hq : Γ ⊢[PRAAx] le one q)
    (ih : Γ ⊢[PRAAx] integral (powers q j) (phi q)) :
    Γ ⊢[PRAAx] integral (powers q (succ j)) (phi q) := by
  unfold integral
  ipra_enter [hi] with [hq,ih] using [subst_powers,subst_integer,subst_entry,subst_integral,phi]
  ipra_scope i sh Δ
  have hm := totient_positive _ hq
  exact transport (orbit_succ _ _ _ _ _ _ hm (shape _) hi)
    (difference (pad ih _) (get ih hm) (tail hq hi))

theorem power_integer (j : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] integral (powers q j) (phi q) := by
  ipra_binduct j (syntaxOf (powers (Syn.shift q) (var 0)) (phi (Syn.shift q)))
    using [subst_integral,subst_powers,phi]
  · exact initial _
  · ipra_step [ih] with [hq] using [subst_integral,subst_powers,phi]
    exact advance hq ih

theorem matrix_integer (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] integer (cell (reduction q) i j) :=
  transport (at_slot hi hj) (get (power_integer _ hq) (slot_range _ _ hi))

#print axioms power_integer
#print axioms matrix_integer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
