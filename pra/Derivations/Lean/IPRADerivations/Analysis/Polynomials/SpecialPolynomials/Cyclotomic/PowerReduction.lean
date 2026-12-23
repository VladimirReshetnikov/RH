import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramTable
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicCyclicBasis
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianPolynomialMultiplicationMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicVandermondeResidual
import IPRADerivations.Analysis.Polynomials.Elimination.Bivariate.Rational.RationalBivariateGaussianEmbedding
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianVandermondeCompletionElimination
import IPRADerivations.Analysis.Polynomials.RootFinding.BalancedRadius.GaussianBalancedRadiusSyntax
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.TotientCorollaries

/-! The reduction R has q columns in the power basis of degree φ(q).
Column j is the literal orbit of 1 under the monic companion of Φq,
read with constant coefficient first. The initial φ(q) columns are the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianPolynomialMonicCompanion (rowShape values_length)
open GaussianMonicCyclicBasis (orbit subst_orbit orbit_basis orbit_wrap basis)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_pred)
open GaussianRationalFiberVandermonde (table subst_table table_lookup delta)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianRationalMetric (qnegative)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q i j : PTm n}

def modulus (q : PTm n) := coefficientRows (cyclotomicRow q) (phi q)

def powers (q j : PTm n) :=
  orbit (modulus q) (phi q) zero (embed scalarZero) j

def body : PTm 3 := entry (powers (var 2) (var 1)) (slot (phi (var 2)) (var 0))
def reduction (q : PTm n) := table body (phi q) q q

ipra_subst modulus [subst_coefficientRows,subst_cyclotomicRow,phi]
ipra_subst powers [subst_orbit,subst_modulus,phi,subst_embed,subst_scalarZero]
ipra_subst reduction [subst_table,phi]

theorem shape (q : PTm n) : Γ ⊢[PRAAx] rowShape (modulus q) (phi q) zero :=
  RationalBivariateGaussianEmbedding.embedded_row_shape _ _ _

theorem size (q j : PTm n) : Γ ⊢[PRAAx] length (powers q j) ≐ phi q :=
  values_length _ _ _

theorem at_slot (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (reduction q) i j ≐ entry (powers q j) (slot (phi q) i) := by
  refine (table_lookup body _ _ _ _ _ hi hj).eqTrans ?_
  simp [body,subst_powers,slot,phi]
  exact .eqRefl _

theorem at_power (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j q) :
    Γ ⊢[PRAAx] cell (reduction q) i j ≐ coefficient (powers q j) (pred (phi q)) i :=
  (at_slot hi hj).eqTrans (entry_congr (.eqRefl _) (slot_pred _ _ (AnalyticNumberTheory.Order.phi_positive hq)))

theorem identity (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (reduction q) i j ≐ delta i j := by
  have hj' := lt_of_lt_of_le hj (phi_le_self q)
  refine (at_slot hi hj').eqTrans ((orbit_basis _ _ _ _ _ _ (AnalyticNumberTheory.Order.phi_positive hq)
    (shape q) hj (slot_range _ _ hi)).eqTrans ?_)
  have pos : Γ ⊢[PRAAx] slot (phi q) i + succ j ≐ j+succ (slot (phi q) i) := by ipra_ring
  have e : Γ ⊢[PRAAx] basis (phi q) j (slot (phi q) i) ≐ basis (phi q) (slot (phi q) i) j :=
    GaussianVandermondeCompletionElimination.delta_congr pos (.eqRefl (phi q))
  exact e.eqTrans ((GaussianMonicCyclicBasis.basis_slot _ _ _ hi).eqTrans
    (GaussianVandermondeCompletionElimination.delta_symm _ _))

/-- The first column beyond the identity is the negated tail, in ascending degree order. -/
theorem at_wrap (hq : Γ ⊢[PRAAx] le two q) (hi : Γ ⊢[PRAAx] lt i (phi q)) :
    Γ ⊢[PRAAx] cell (reduction q) i (phi q) ≐
      qnegative (embed (entry (entry (cyclotomicRow q) (slot (phi q) i)) zero)) := by
  have hm := AnalyticNumberTheory.Order.phi_positive (le_trans Common.one_le_two hq)
  have hr := slot_range _ _ hi
  refine (at_slot hi (TotientCorollaries.phi_lt hq)).eqTrans ?_
  refine (orbit_wrap (modulus q) (phi q) zero (embed scalarZero) _ hm (shape q) hr).eqTrans ?_
  exact MetricTactics.qnegative_congr
    (CyclotomicRowsEulerRows.single_row_value (cyclotomicRow q) _ _ (embed scalarZero) hr)

#print axioms at_wrap
#print axioms at_power
#print axioms identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
