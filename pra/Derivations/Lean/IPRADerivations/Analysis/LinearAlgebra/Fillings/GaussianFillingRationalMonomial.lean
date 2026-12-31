import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingOccupancy
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalMonomialBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianFiniteSumSquaredNorm
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder

/-! # Rational diagonal monomials of decoded fillings

The row weights may have unrelated denominators. For squared moduli
the nonnegativity hypothesis is automatic. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianFillingOccupancy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (initial)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open GaussianFiniteSumSquaredNorm (normBody squared_norm_nonnegative)
open GaussianRationalMetric (subst_qnormSq)
open Products (fact)
open RationalArgmin (rationalLE transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteProduct (product)
open RationalFiniteSum (sum)
open RationalMonomialBound (powers of_factorial_le)
open RationalNonnegativeFiniteSums (sum_nonnegative)
open RationalPowerOrder (rational_power_monotone)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSignedInteger (natCode natCode_nonnegative)
open TerminalFillingDiagramRows (decodedFilling)
open TerminalFillingProductAction (fillingValid retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N i x : PTm n} {h : PTm 2}

/-- With total size E and conjugate partition λ, every retained filling
has `E! ∏ rᵢ^μᵢ ≤ (∏ λᵢ!) (∑ rᵢ)^E` for nonnegative rational rᵢ. -/
theorem decoded_rational_monomial_le (r : PTm 2) (y : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (positive : Γ ⊢[PRAAx] nonnegativeRows r N y) :
    let E := ap2 (sumF h) d x
    let μ := oB (incidence h)
    let z := pairT d (pairT x (decodedFilling D d i))
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact E)) (product (powers r μ) N (pairT y z)))
      (multiply (natCode F) (power (sum r N y) E)) :=
  of_factorial_le r _ N y _ positive (decoded_total hd hi schedule) (decoded_factorial_le hd hi schedule)

/-- Replace the total by any upper bound, for instance a trace bound
when the weights are row sums of squared moduli. -/
theorem decoded_rational_monomial_le_of_mass (r : PTm 2) (y T : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (rows : Γ ⊢[PRAAx] nonnegativeRows r N y) (mass : Γ ⊢[PRAAx] rationalLE (sum r N y) T) :
    let E := ap2 (sumF h) d x
    let μ := oB (incidence h)
    let z := pairT d (pairT x (decodedFilling D d i))
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact E)) (product (powers r μ) N (pairT y z)))
      (multiply (natCode F) (power T E)) := by
  intro E μ z F
  exact transitive (decoded_rational_monomial_le _ _ hd hi schedule rows)
    (multiply_monotone (natCode F) _ _ (natCode_nonnegative F)
      (rational_power_monotone (sum_nonnegative _ _ _ rows) mass E))

/-- A bound for the total squared modulus alone suffices for the diagonal
monomial, even when some entries vanish. -/
theorem decoded_squared_monomial_le (t : PTm 2) (y T : PTm n)
    (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) (schedule : Γ ⊢[PRAAx] fits D d N h x)
    (mass : Γ ⊢[PRAAx] rationalLE (sum (normBody t) N y) T) :
    let E := ap2 (sumF h) d x
    let μ := oB (incidence h)
    let z := pairT d (pairT x (decodedFilling D d i))
    let F := ap2 (prodF (factorials (oB (initial h)))) N (pairT d x)
    Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact E)) (product (powers (normBody t) μ) N (pairT y z)))
      (multiply (natCode F) (power T E)) := by
  refine decoded_rational_monomial_le_of_mass _ _ _ hd hi schedule ?_ mass
  refine .allImpI ?_
  simp only [normBody,inst2,subst_qnormSq]
  exact squared_norm_nonnegative _

#print axioms decoded_rational_monomial_le
#print axioms decoded_rational_monomial_le_of_mass
#print axioms decoded_squared_monomial_le

end LeanProofs.IPRA.Analysis.GaussianFillingOccupancy
