import IPRADerivations.Algebra.FiniteSeries.RationalRootSeries
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ResidueAddition

/-! # Addition of scaled rational coefficients

With a fixed degree the clearing factor and the root power are common
to both terms. Addition needs no assumption on the chosen root. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalArithmetic (multiply add)
open LeanProofs.IPRA.Analysis.RationalGaussianEmbedding (scalarZero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode)
open LeanProofs.IPRA.Analysis.RationalDeterminantPrimeIntegral (integral)
open LeanProofs.IPRA.Analysis.RationalPrimeDivisibility (cleared_residue_add cleared_residue_zero)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_rational_add (p k F R S X i x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) x))
    (hy : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) y)) :
    let A := scaledRationalAt p k F R S X i
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) (add x y)) ⋏
      coeffAdd (pw p k) F (A x) (A y) ≐ A (add x y) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have eq := cleared_residue_add p k i x y hp hx hy
  refine .andI eq.andE₁ ((scalar_add_vec _ _ _ _ _ pos).eqSymm.eqTrans ?_)
  exact coeff_scale_residue _ _ _ _ _ pos eq.andE₂

theorem scaled_rational_zero (p k F R S X i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p i)) scalarZero) ⋏
      scaledRationalAt p k F R S X i scalarZero ≐ coeffZero (pw p k) F := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have eq := cleared_residue_zero p k i hp
  exact .andI eq.andE₁ (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos eq.andE₂)

#print axioms scaled_rational_add
#print axioms scaled_rational_zero

end LeanProofs.IPRA.Algebra.FiniteSeries
