import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEulerRows
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicDifferent
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicMonicGenerator
import IPRADerivations.Analysis.RationalArithmetic.RationalAlgebra
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.OrderTactics

/-! # Euler rank of the computed cyclotomic polynomial

The scalar and singleton-row constructions of X F′ agree exactly after
multiplication by the degree of each term. For Φ_P the norm of its
remainder divides P^φ(P), which proves full rank without a field test. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode sequence_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open CyclotomicRowsEulerRows (eulerRows euler_row_lookup subst_eulerRows differentRows subst_differentRows)
open GaussianRationalMonicReduction (singleton subst_singleton)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianEmbedding (scalarZero rational_equal_of_embed scalar_recode_equal)
open RationalMonicRepresentation (regular subst_regular)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalScalarRows (rows row_at shaped subst_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace RationalMonicEulerRows

private theorem coefficient_product (P m i : PTm n) (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] value P m i ≐ RationalArithmetic.multiply (natCode (monus m i))
      (entry (RationalBivariateGaussianEmbedding.monicValues (rows P m) m scalarZero) i) := by
  have e := (coefficient_at P m i hi).eqTrans
    (RationalBivariateGaussianEmbedding.monic_value_at _ _ _ scalarZero _ (shaped P m) hi).eqSymm
  have r := scalar_recode_equal _ _ (rational_equal_of_embed _ _ e)
  exact (RationalDivision.multiply_recode_right _ _).eqSymm.eqTrans
    ((RationalAlgebra.multiply_congr (.eqRefl _) r).eqTrans (RationalDivision.multiply_recode_right _ _))

theorem table_eq_eulerRows (P m : PTm n) :
    Γ ⊢[PRAAx] table P m ≐ eulerRows (rows P m) m := by
  apply sequence_eq_of_entries
  ipra_enter [hi] using [subst_table,subst_rows,subst_eulerRows]
  ipra_scope i _ Δ shifting [P,m]
  have c : Δ ⊢[PRAAx] entry (sequence body (succ m') (pairT P' m')) i ≐ value P' m' i := by
    refine (sequence_decode body hi).eqTrans ?_
    ipra_eval [body]
  refine (row_at _ _ _ hi).eqTrans (Prf.eqTrans ?_ (euler_row_lookup (rows P' m') m' i hi).eqSymm)
  exact sequence_congr (var 1) (.eqRefl one) (c.eqTrans (coefficient_product P' m' i hi))

theorem element_eq_differentRows (P m : PTm n) :
    Γ ⊢[PRAAx] element P m ≐ differentRows (rows P m) m := by
  unfold element differentRows
  ipra_rw [table_eq_eulerRows P m]

#print axioms coefficient_product
#print axioms table_eq_eulerRows
#print axioms element_eq_differentRows

end RationalMonicEulerRows

namespace CyclotomicPowerColumn

open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree subst_cyclotomicRow subst_cyclotomicDegree)
open RationalMonicEulerRows (element element_eq_differentRows)
open TerminalVacuumCyclotomicDifferent (norm_divides)

theorem different_regular (k : PTm n) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix (cyclotomicRow (succ k))
      (differentRows (cyclotomicRow (succ k)) (cyclotomicDegree (succ k)))
      (cyclotomicDegree (succ k))) (cyclotomicDegree (succ k)) := by
  have pos := pw_one_le (Common.one_le_succ (Γ := Γ) k) (cyclotomicDegree (succ k))
  have nz := OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl one) (factor_of_dvd (norm_divides k)) pos)
  exact RationalFullRank.full_of_nonzero _ _ nz

theorem euler_rank {P : PTm n} (hP : Γ ⊢[PRAAx] le one P) :
    let m := phi P
    let F := coefficientList P
    Γ ⊢[PRAAx] regular (multiplicationMatrix (rows F m) (element F m) m) m := by
  dsimp only
  ipra_rw [element_eq_differentRows (coefficientList P) (phi P),coefficient_rows hP] using
    [subst_regular,subst_multiplicationMatrix,subst_differentRows]
  have h := different_regular (Γ := Γ) (pred P)
  ipra_rw [← Common.pos_of_one_le hP,cyclotomic_degree_phi P hP] at h using
    [subst_regular,subst_multiplicationMatrix,subst_differentRows,subst_cyclotomicRow,subst_cyclotomicDegree]
  exact h

#print axioms different_regular
#print axioms euler_rank

end CyclotomicPowerColumn

end LeanProofs.IPRA.Analysis
