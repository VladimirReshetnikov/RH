import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorial

/-! # Multiplicative closure of the quadratic factorial bound

At a split i+j the binomial coefficient pays the change of factorial
and floor((i+j)/2) covers both lower half-degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalQuadraticFactorial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul)
open LeanProofs.IPRA.Combinatorics.KummerDigits (val_binom_add)
open Products (fact)
open RationalPrimeValuation (val_prime_power)
open RationalFactorialIntegral (change_factor)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_multiply subst_integral)
open GaussianRationalSyntheticBounds (natCode natCode_multiply subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def admissible (p d x : PTm n) := integral p (multiply (natCode (quadraticFactorial p d)) x)
ipra_subst admissible [subst_integral,subst_multiply,subst_natCode,subst_quadraticFactorial]

theorem quadratic_value (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] val p (quadraticFactorial p d) ≐ quo d two + val p (fact d) :=
  (val_mul hp (Common.pos_pw (Common.pos_of_two_le hp.andE₁) (quo d two))
    (fact_pos d)).eqTrans (congrAdd (val_prime_power _ _ hp) (.eqRefl _))

theorem product_cost (p i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (quadraticFactorial p i * quadraticFactorial p j))
      (val p (quadraticFactorial p (i+j))) := by
  have h : Γ ⊢[PRAAx] le (quo i two + quo j two) (quo (i+j) two) := by
    apply Division.le_quo_of_mul_le (.eqRefl two)
    exact le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add
      (Division.mul_quo_le (.eqRefl two)) (Division.mul_quo_le (.eqRefl two)))
  have v := (val_mul hp (Common.pos_of_one_le (positive p i hp))
    (Common.pos_of_one_le (positive p j hp))).eqTrans
      (congrAdd (quadratic_value p i hp) (quadratic_value p j hp))
  refine le_congr v.eqSymm (quadratic_value p (i+j) hp).eqSymm ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add h (le_of_eq_add (val_binom_add hp i j)))

private theorem regroup (a b x y : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply (natCode a) x) (multiply (natCode b) y) ≐
      multiply (natCode (a*b)) (multiply x y) := by
  have e := (multiply_associative (Γ := Γ) (natCode a) x (natCode b)).eqTrans
    ((multiply_congr (.eqRefl _) (multiply_commutative _ _)).eqTrans
      ((multiply_associative _ _ _).eqSymm.eqTrans
        (multiply_congr (natCode_multiply _ _) (.eqRefl _))))
  exact (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr e (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem admissible_mul (p i j x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] admissible p i x) (hy : Γ ⊢[PRAAx] admissible p j y) :
    Γ ⊢[PRAAx] admissible p (i+j) (multiply x y) := by
  have h := integral_multiply _ _ _ hp hx hy
  ipra_rw [regroup] at h using [subst_integral]
  exact change_factor p _ _ _ hp (Common.one_le_mul _ _ (positive p i hp) (positive p j hp))
    (positive p (i+j) hp) (product_cost p i j hp) h

#print axioms quadratic_value
#print axioms product_cost
#print axioms admissible_mul

end LeanProofs.IPRA.Analysis.RationalQuadraticFactorial
