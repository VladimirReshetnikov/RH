import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassReduction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDiscriminantScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct

/-! The embedded cyclotomic tail coefficients are signed integers. Subtracting a
product of two such integers preserves the signed integer interpretation. -/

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

theorem transport {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) (h : Γ ⊢[PRAAx] integer y) :
    Γ ⊢[PRAAx] integer x := integer_of_signed ((recode_congr e).eqTrans h)

theorem embedded {x : PTm n} (h : Γ ⊢[PRAAx] denominatorOf x ≐ one) :
    Γ ⊢[PRAAx] integer (embed x) := by
  let a := numeratorOf x
  have eq : Γ ⊢[PRAAx] RationalArithmetic.recode x ≐ integerCode a :=
    normalize_integer a a _ (le_congr (.eqRefl _) h.eqSymm (le_refl _))
      (ZT.derive (by simp [natEq h]))
  have e : Γ ⊢[PRAAx] embed x ≐ signed a.pos a.neg :=
    congrPairT (eq.eqTrans (recode_code a).eqSymm) (.eqRefl _)
  exact transport e (integer_signed _ _)

theorem tail (hq : Γ ⊢[PRAAx] le one q) (hr : Γ ⊢[PRAAx] lt r (phi q)) :
    Γ ⊢[PRAAx] integer (entry (monicValues (modulus q) (phi q) (embed scalarZero)) (succ r)) := by
  have h := SpreadNeighborOrderEvaluation.change_count
    (CyclotomicExactDegree.cyclotomic_degree_phi q hq) (CyclotomicProgramTable.cyclotomic_row_integer q)
  exact transport ((GaussianPolynomialMonicCompanion.monic_tail _ _ _ _ hr).eqTrans
    (CyclotomicRowsEulerRows.single_row_value (cyclotomicRow q) _ _ _ hr))
    (embedded (integer_entry_at _ _ _ (integer_row_at _ _ _ _ h hr) (le_refl _)))

theorem difference {x y z : PTm n} (a : Γ ⊢[PRAAx] integer x)
    (b : Γ ⊢[PRAAx] integer y) (c : Γ ⊢[PRAAx] integer z) :
    Γ ⊢[PRAAx] integer (qsub x (qmul y z)) := by
  have e := (recode_eq _ (GaussianRationalHorner.qmul_canonical y z)).eqSymm.eqTrans
    (SpreadNeighborIntegralProduct.multiply b c)
  exact SpreadNeighborIntegralProduct.add a
    (transport ((GaussianInverseBinomialRows.negative_congr e).eqTrans (signed_neg _ _)) (integer_signed _ _))

#print axioms tail
#print axioms difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
