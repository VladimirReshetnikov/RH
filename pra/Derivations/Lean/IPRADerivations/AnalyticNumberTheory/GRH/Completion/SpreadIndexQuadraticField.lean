import IPRADerivations.Analysis.LinearAlgebra.Cofactors.Minors.RationalIntegerMinorDeterminants
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalGaussianQuadratic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleDomain

/-! Use X² + 1 as the field polynomial. The Euler rank test works on
the supplied list, while the corrected determinant uses normalized rows.
Both quotient domain tests follow by evaluating at the imaginary unit. -/

set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalCurveFibers (gaussian_one_nonzero)
open GaussianRationalHorner (qzero)
open RationalCartesianPolynomial (leading constant)
open RationalGaussianEmbedding (scalarOne scalarZero embed embed_congr embed_one embed_zero embed_recode)
open RationalGaussianQuadratic (modulus)
open RationalIntegerMinorDeterminants (normalize_unit_denominator)
open RationalMonicDomain (domain_of_separating quadratic_separation quadratic_domain)
open TerminalCrossScalar (rows shaped)
open TerminalLatticeCyclic (normalized normalized_at)
open TerminalLatticeSource (integers singleton)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quadraticField (a : Data 1) : Data 1 :=
  { a with degree := two, generator := modulus }

theorem quadratic_integers : Γ ⊢[PRAAx] integers modulus two := by
  unfold integers
  ipra_enter [hi] using [RationalGaussianQuadratic.subst_modulus]
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hi) as [a,b]
  · ipra_rw [le_antisymm (Common.le_of_lt_succ a) (zero_le _),leading scalarZero scalarOne]
    exact normalize_unit_denominator _
  ipra_rw [b,constant scalarZero scalarOne]
  exact normalize_unit_denominator _

theorem quadratic_constant :
    Γ ⊢[PRAAx] neg (embed (entry modulus (pred two)) ≐ qzero) := by
  have e := (entry_congr (Γ := Γ) (.eqRefl modulus) (pred_succ one)).eqTrans (constant _ _)
  exact .impI (gaussian_one_nonzero.impE (((embed_congr e).eqTrans embed_one).eqSymm.wk.eqTrans Prf.hyp0))

theorem quadratic_rank : Γ ⊢[PRAAx] TerminalEulerRank.test modulus two :=
  TerminalQuotientDomain.full (rows modulus two) (TerminalEulerRows.element modulus two) two
    Common.one_le_two (sequence_length _ _ _) (shaped _ _) (TerminalEulerRows.shape _ _)
    (domain_of_separating Common.one_le_two (sequence_length _ _ _) (shaped _ _)
      RationalGaussianQuadratic.root quadratic_separation)
    (TerminalEulerConstant.nonzero _ _ Common.one_le_two quadratic_constant)

theorem quadratic_field {Δ : List (Fm PTm 1)} (a : Data 1) (L r : PTm 1) :
    Δ ⊢[PRAAx] fieldInput (quadraticField a) L r := by
  let F := rows (normalized (modulus : PTm 1) two) two
  have read (j : PTm 1) (hj : Δ ⊢[PRAAx] lt j two) :
      Δ ⊢[PRAAx] embed (cell F j zero) ≐ embed (entry modulus j) :=
    (embed_congr ((singleton _ _ _ hj).eqTrans (normalized_at _ _ _ hj))).eqTrans (embed_recode _)
  refine .andI Common.one_le_two (.andI quadratic_integers (.andI ?_ quadratic_constant))
  exact quadratic_domain (sequence_length _ _ _) (shaped _ _)
    ((read zero Common.one_le_two).eqTrans ((embed_congr (leading _ _)).eqTrans embed_zero))
    ((read one (le_refl two)).eqTrans ((embed_congr (constant _ _)).eqTrans embed_one))

#print axioms quadratic_field
#print axioms quadratic_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
