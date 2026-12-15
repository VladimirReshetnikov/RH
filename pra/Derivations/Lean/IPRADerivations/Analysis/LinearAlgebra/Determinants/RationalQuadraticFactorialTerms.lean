import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalQuadraticFactorialProduct

/-! # Taylor terms with an integral numerator and a quadratic exponential

An ordinary coefficient A/i! has degree i. The term B/(p^j j!) has
degree 2j, as in exp(h Z²/p). Their signed numerators may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalQuadraticFactorial

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul not_dvd_one)
open LeanProofs.IPRA.Combinatorics.KummerDigits (val_binom_add)
open Products (fact)
open RationalPrimeValuation (val_prime_power)
open RationalFactorialIntegral (change_factor)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalDeterminantPrimeIntegral (integral integral_normalize subst_integral)
open GaussianRationalSyntheticBounds (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cancel_denominator (D : PTm n) (a : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (natCode D) (normalize a D) ≐ normalize a one := by
  have v := RationalRepresentations.represents_multiply (Γ := Γ) _ _ _ _ _ _
    (natCode_represents D) (normalize_preserves_value a D hd)
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _)
    (normalize_well_formed _ _ (le_refl one)) v (normalize_preserves_value a one (le_refl one))
    (RationalAlgebra.positive_product (le_refl one) hd) (le_refl one)
  ipra_lc

theorem admissible_fraction (p d D : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D)
    (cost : Γ ⊢[PRAAx] le (val p D) (val p (quadraticFactorial p d))) :
    Γ ⊢[PRAAx] admissible p d (normalize a D) := by
  refine change_factor p _ _ _ hp hd (positive p d hp) cost ?_
  ipra_rw [cancel_denominator D a hd] using [subst_integral]
  exact integral_normalize p one a hp (le_refl one) (not_dvd_one hp.andE₁)

theorem ordinary_term (p i : PTm n) (a : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] admissible p i (normalize a (fact i)) :=
  admissible_fraction p i _ a hp (Common.one_le_of_pos (fact_pos i))
    (le_congr (.eqRefl _) (quadratic_value p i hp).eqSymm (le_add_left _ _))

theorem quadratic_term (p j : PTm n) (b : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] admissible p (j+j) (normalize b (pw p j * fact j)) := by
  have pos := Common.pos_pw (Common.pos_of_two_le hp.andE₁) j
  have cost := (val_mul hp pos (fact_pos j)).eqTrans (congrAdd (val_prime_power p j hp) (.eqRefl _))
  have h : Γ ⊢[PRAAx] le j (quo (j+j) two) :=
    Division.le_quo_of_mul_le (.eqRefl two) (le_congr (by ipra_ring) (.eqRefl _) (le_refl (j+j)))
  have f := le_trans (le_add_right _ _) (le_of_eq_add (val_binom_add hp j j))
  exact admissible_fraction p (j+j) _ b hp
    (Common.one_le_mul _ _ (Common.one_le_of_pos pos) (Common.one_le_of_pos (fact_pos j)))
    (le_congr cost.eqSymm (quadratic_value p (j+j) hp).eqSymm (Common.add_le_add h f))

theorem mixed_term (p i j : PTm n) (a b : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] admissible p (i+(j+j))
      (multiply (normalize a (fact i)) (normalize b (pw p j * fact j))) :=
  admissible_mul _ _ _ _ _ hp (ordinary_term p i a hp) (quadratic_term p j b hp)

#print axioms cancel_denominator
#print axioms admissible_fraction
#print axioms ordinary_term
#print axioms quadratic_term
#print axioms mixed_term

end LeanProofs.IPRA.Analysis.RationalQuadraticFactorial
