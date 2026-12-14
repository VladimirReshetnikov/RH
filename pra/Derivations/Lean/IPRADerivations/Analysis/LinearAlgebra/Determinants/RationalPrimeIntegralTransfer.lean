import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor

/-! # Transfer prime integrality to a reduced rational representative -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeIntegralTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (nonzero value ratio value_ratio value_multiply congr_value)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeIntegralSum (integral_of_nonnegative integral_of_scaled_terms)
open RationalArgmin (rationalEq)
open RationalNormalForm (wellFormed)
open RationalPrimeSumFloor (floor_of_equal sum_floor atLeast scale_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Rational equality need not preserve the denominator test on arbitrary
codes. Only the destination needs to be reduced. -/
theorem integral_of_equal (p x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] wellFormed x) (eq : Γ ⊢[PRAAx] rationalEq x y)
    (hy : Γ ⊢[PRAAx] integral p y) : Γ ⊢[PRAAx] integral p x := by
  have d := denominator_valuation_zero p y hp hy
  have bound : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p y) :=
    le_congr ((zero_add _).eqTrans d).eqSymm (.eqRefl _) (zero_le _)
  exact integral_of_nonnegative p x hp hx
    (floor_of_equal p x y (ZT.ofNat zero) hp eq (.impI bound.wk))

/-- A normalized entry equal to p^(-k) times a sum is integral as soon
as every nonzero summand has valuation at least k. -/
theorem integral_of_sum_floor (f : PTm 2) (p y N x : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] wellFormed y)
    (eq : Γ ⊢[PRAAx] rationalEq y
      (multiply (ratio p k.neg k.pos) (RationalFiniteSum.sum f N x)))
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos,Syn.shift k.neg⟩ (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] integral p y :=
  integral_of_equal _ _ _ hp hy eq
    ((scale_iff _ _ k hp).iffMp (sum_floor f p N x k hp terms))

#print axioms integral_of_equal
#print axioms integral_of_sum_floor

end LeanProofs.IPRA.Analysis.RationalPrimeIntegralTransfer
