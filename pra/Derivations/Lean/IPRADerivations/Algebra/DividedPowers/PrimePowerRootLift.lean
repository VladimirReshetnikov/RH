import IPRADerivations.Algebra.DividedPowers.ScalarRootLift
import IPRADerivations.Algebra.DividedPowers.ExtensionRoots

/-! # Square roots of negative units at odd prime powers

For γ² = X − δ and Xᴰ = pU, the error disappears at exponent Dk
modulo pᵏ. Both inverses in the finite correction are computed at
the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (primePowerInverse subst_primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def primePowerRoot (q F R S p k D δ γ X : PTm n) :=
  scalarRootLift q F R S γ X (primePowerInverse p k δ) (primePowerInverse p k (num 32)) (D*k)

omit [Coefficients] in
ipra_subst primePowerRoot [subst_scalarRootLift, subst_primePowerInverse]

variable [ModularCoefficients] (c : TableContext Γ)

theorem prime_power_root (p k D δ γ X U : PTm n)
    (hq : c.q = pw p k) (hk : Γ ⊢[PRAAx] le one k) (len : Γ ⊢[PRAAx] le one c.N)
    (hp : Γ ⊢[PRAAx] prime p) (odd : Γ ⊢[PRAAx] rem p two ≐ one)
    (unit : Γ ⊢[PRAAx] neg (dvd p δ))
    (hγ : constantTable c γ ^ 2 = constantTable c X - tableScalar c δ)
    (root : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X D ≐ coeffScale c.q c.F p U) :
    let α := primePowerRoot c.q c.F c.R c.S p k D δ γ X
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) α ≐ α ⋏
      coeffMul c.q c.F c.R c.S α α ≐ coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ) := by
  obtain ⟨parity, inv⟩ := lift_parameters c p k hq hk hp odd
  refine .andI (scalar_root_fixed c γ X _ _ _) (scalar_root_square c γ X δ _ _ _ len parity inv ?_ ?_ hγ)
  · rw [hq]
    exact prime_power_inverse _ _ _ hp hk unit
  · have h := c.hq
    have hr := c.hR
    rw [hq] at h hr root ⊢
    exact coeff_parameter_nilpotent _ _ _ _ _ _ _ _ h c.hF hr root

#print axioms subst_primePowerRoot
#print axioms prime_power_root

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
