import Mathlib.Algebra.Polynomial.AlgebraMap
import IPRADerivations.Algebra.DividedPowers.InitialPolynomialRows
import IPRADerivations.Algebra.DividedPowers.ImaginaryLift
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence
import IPRADerivations.Foundations.NumeralPrimes

/-! # Inverting a polynomial value congruent to one

Read the negative of the polynomial value from the initial row.
After multiplying by the base p, its kth power is zero at precision
pᵏ. A coded geometric sum gives an inverse even for a variable k. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)
open LeanProofs.IPRA.PTm (num)
open Coefficients Polynomial

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
  (c : TableContext Γ) {p : ℕ} {k : PTm n}

theorem constant_residue_unit (p k a : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hq : c.q = pw p k) :
    IsUnit (1 - tableScalar c p * constantTable c a) := by
  have nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S (coeffScale c.q c.F p a) k ≐
      coeffZero c.q c.F := by
    have hr := c.hR
    rw [hq] at hr ⊢
    exact coeff_multiple_nilpotent _ _ _ _ _ _ _ hp hk c.hF hr (le_refl _)
  rw [← constant_table_scale]
  exact isUnit_iff_exists_inv.mpr ⟨_, constant_geometric c _ _ nil⟩

theorem polynomial_residue_unit (hp : 2 ≤ p) (hk : Γ ⊢[PRAAx] le one k)
    (hq : c.q = pw (num p) k) (hn : Γ ⊢[PRAAx] le one c.N) (a : PTm n) (P : ℤ[X]) :
    IsUnit (1 + p * aeval (constantTable c a) P) := by
  let f := initialHom c hn
  have eq : aeval (f (constantTable c a)) P = f (aeval (constantTable c a) P) :=
    aeval_algHom_apply f.toIntAlgHom _ _
  have fixed : f (constantTable c a) = constantTable c a := row_constant c hn a
  rw [fixed] at eq
  obtain ⟨b, hb⟩ := initial_code c hn (-(aeval (constantTable c a) P))
  change constantTable c b = f _ at hb
  rw [map_neg, ← eq] at hb
  have unit := constant_residue_unit c (num p) k b (num_le hp) hk hq
  rwa [hb, table_scalar_num, mul_neg, sub_neg_eq_add] at unit

#print axioms constant_residue_unit
#print axioms polynomial_residue_unit

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
