import IPRADerivations.Algebra.FiniteSeries.MonicVariables
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueReflection

/-! # Signed scalar units in a monic coefficient algebra

Define both scalars before choosing the relation. This permits a relation
that itself depends on the first scalar. A nonzero residue b supplies the
inverse pairs (−1/b, −b) and (−1/b², −b²) at every positive precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (pred_square_rem primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse_pair_product {q a b c d : PTm n} (hq : Γ ⊢[PRAAx] le two q)
    (hab : Γ ⊢[PRAAx] rem (a*b) q ≐ one) (hcd : Γ ⊢[PRAAx] rem (c*d) q ≐ one) :
    Γ ⊢[PRAAx] rem ((a*c)*(b*d)) q ≐ one := by
  have e : Γ ⊢[PRAAx] (a*c)*(b*d) ≐ (a*b)*(c*d) := by ipra_ring
  have r : Γ ⊢[PRAAx] rem one q ≐ one :=
    (Division.div_mod_of_lt (Common.pos_of_two_le hq) hq).andE₂
  refine (congrAp2 remF e (.eqRefl q)).eqTrans ?_
  exact (Division.rem_mul_congr_all (hab.eqTrans r.eqSymm) (hcd.eqTrans r.eqSymm)).eqTrans
    ((congrAp2 remF (one_mul one) (.eqRefl q)).eqTrans r)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients]

theorem monic_scalar_pair (q F R S u v : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (inv : Γ ⊢[PRAAx] rem (u*v) q ≐ one) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScalar q F zero zero u) (coeffScalar q F zero zero v) ≐
      coeffUnit q F R S := by
  have e := MonicCoefficients.monic_same_unit q F R S hq hF hR
  exact (mul_pair_congr q F R S (scalar_right_congr q F u e) (scalar_right_congr q F v e)).eqTrans
    (scalar_unit_inverse q F R S u v hq hF hR inv)

theorem negative_prime_unit (p k F R S b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    let q := pw p k
    let j := primePowerInverse p k b
    let L := coeffScalar q F zero zero
    Γ ⊢[PRAAx] coeffMul q F R S (L (pred q * j)) (L (pred q * b)) ≐ coeffUnit q F R S := by
  intro q j L
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  exact monic_scalar_pair q F R S _ _ hq hF hR
    (inverse_pair_product hq (pred_square_rem q hq) (prime_power_inverse p k b hp hk hb))

theorem negative_prime_square_unit (p k F R S b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hb : Γ ⊢[PRAAx] neg (rem b p ≐ zero)) :
    let q := pw p k
    let j := primePowerInverse p k b
    let L := coeffScalar q F zero zero
    Γ ⊢[PRAAx] coeffMul q F R S (L (pred q * (j*j))) (L (pred q * (b*b))) ≐ coeffUnit q F R S := by
  intro q j L
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have inv := prime_power_inverse p k b hp hk hb
  exact monic_scalar_pair q F R S _ _ hq hF hR
    (inverse_pair_product hq (pred_square_rem q hq) (inverse_pair_product hq inv inv))

#print axioms inverse_pair_product
#print axioms monic_scalar_pair
#print axioms negative_prime_unit
#print axioms negative_prime_square_unit

end LeanProofs.IPRA.Algebra.FiniteSeries
