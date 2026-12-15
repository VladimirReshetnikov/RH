import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedAgreement

/-! # Integrality of a rational quotient from a bound on the dividend -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalNormalForm (wellFormed)
open RationalArithmetic (multiply)
open GaussianRationalSyntheticBounds (natCode)
open Valuation (val)
local notation "ν" => RationalPrimeValuation.value

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient_integral (p d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one d) (hy : Γ ⊢[PRAAx] wellFormed y)
    (eq : Γ ⊢[PRAAx] multiply (natCode d) y ≐ x)
    (h : Γ ⊢[PRAAx] nonzero x ⟶ zle (ZT.ofNat (val p d)) (ν p x)) :
    Γ ⊢[PRAAx] integral p y := by
  refine RationalPrimeIntegralSum.integral_of_nonnegative p y hp hy ?_
  ipra_enter [nz] with [hp,hd,eq,h]
  have m := natural_multiple_value p d y hp hd nz
  have paid : nonzero y :: Γ ⊢[PRAAx] zle (ZT.ofNat (val p d)) (ν p (multiply (natCode d) y)) := by
    ipra_rw [eq] using [subst_value]
    apply h.impE
    ipra_rw [eq.eqSymm] using [subst_nonzero]
    exact m.andE₁
  ipra_zle zsl paid with -ZT.toZ_eq m.andE₂

#print axioms quotient_integral

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
