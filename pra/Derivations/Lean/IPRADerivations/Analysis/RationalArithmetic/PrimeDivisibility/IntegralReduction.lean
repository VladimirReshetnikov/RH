import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! Collect scaled natural summands and reduce the sum modulo the lift modulus, accounting for the denominator of the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Fermat (subst_prime)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr natCode_add)
open RationalAlgebra (multiply_add multiply_congr)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_natural_sum (f : PTm 2) (p c N x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ integral (Syn.shift p)
      (multiply (Syn.shift c) (natCode (inst2 f (var 0) (Syn.shift x)))))) :
    Γ ⊢[PRAAx] integral p (multiply c (natCode (ap2 (sumF f) N x))) := by
  ipra_induct_upto N using [subst_integral,subst_multiply,subst_natCode]
  · ipra_rw [sum_zero,RationalDivision.multiply_zero_right] using
      [subst_integral,subst_multiply,subst_natCode]
    exact nat_integral _ zero hp
  · ipra_step [ih,hi] with [hp] using [subst_integral,subst_multiply,subst_natCode,subst_prime]
    refine integral_congr _ ?_ (integral_add _ _ _ hp ih (h.allOpen.wk.wk.impE hi))
    exact (multiply_congr (.eqRefl _) ((natCode_congr (sum_succ' _ _ _)).eqTrans
      (natCode_add _ _).eqSymm)).eqTrans (multiply_add _ _ _)

theorem integral_after_reduction (p H v c x y u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p v)) c))
    (high : Γ ⊢[PRAAx] le v H)
    (red : Γ ⊢[PRAAx] rem x (pw p H) ≐ y)
    (paid : Γ ⊢[PRAAx] integral p (multiply (natCode u) (multiply c (natCode x)))) :
    Γ ⊢[PRAAx] integral p (multiply (natCode u) (multiply c (natCode y))) := by
  have eq := agree_congr (natCode_congr red) (.eqRefl _) (agree_remainder p H x hp)
  have h := coupling_precision p zero v _ _ _ hp hc
    (sDivisible_mono hp
      (le_congr (zero_add _).eqSymm (.eqRefl _) high) eq)
  exact integral_of_agreement hp (nat_integral _ _ hp) h paid

#print axioms integral_natural_sum
#print axioms integral_after_reduction

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
