import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTraceCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalReading
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarCriterion

/-! # Residues of power traces at a finite place

Integral matrices that agree modulo a prime power have the same
trace residue at that precision. Taking any natural power preserves
the precision, including in residue characteristic dividing the order
of the matrix or the exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (power subst_power power_zero power_succ power_integral)
open RationalDeterminantPrimeIntegral (integral integral_add integral_negative)
open RationalFiniteSum (sum_well_formed)
open RationalMatrixAlgebra (integralRect subst_integralRect matEq_refl)
open RationalMatrixTraceAndProjectors (matTrace diagSumBody)
open RationalPrimeDivisibility (scalarResidue scalar_residue_eq_of_agreement sDivisible_of_atLeast)
open RationalPrimeIntegralSum (integral_of_nonnegative)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k A B m : PTm n}

theorem trace_integral (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integralRect p A m m) :
    Γ ⊢[PRAAx] integral p (matTrace A m) :=
  integral_of_nonnegative _ _ hp (sum_well_formed diagSumBody m A) (trace_bound hp (of_integral hp ha))

theorem traceResidue_eq_of_modAt (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (h : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] scalarResidue p k (matTrace A m) ≐ scalarResidue p k (matTrace B m) := by
  have a := trace_integral hp ha
  have b := trace_integral hp hb
  exact scalar_residue_eq_of_agreement hp a b
    (sDivisible_of_atLeast (integral_add _ _ _ hp a (integral_negative _ _ hp b)) (trace_modAt hp h))

theorem power_modAt (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (h : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] modAt p k (power A m i) (power B m i) m m := by
  ipra_binduct i using [subst_modAt,subst_power]
  · ipra_rw* [power_zero] using [subst_modAt]
    exact eqAt hp (matEq_refl _ _ _)
  ipra_step [ih] with [hp,ha,hb,h] using [subst_prime,subst_integralRect,subst_modAt,subst_power]
  ipra_rw* [power_succ] using [subst_modAt]
  exact transAt hp (leftAt hp ha ih) (rightAt hp h (power_integral _ _ _ _ hp hb))

theorem powerTraceResidue_eq_of_modAt (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integralRect p A m m) (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (h : Γ ⊢[PRAAx] modAt p k A B m m) :
    Γ ⊢[PRAAx] scalarResidue p k (matTrace (power A m i) m) ≐
      scalarResidue p k (matTrace (power B m i) m) :=
  traceResidue_eq_of_modAt hp (power_integral _ _ _ _ hp ha) (power_integral _ _ _ _ hp hb)
    (power_modAt i hp ha hb h)

#print axioms trace_integral
#print axioms traceResidue_eq_of_modAt
#print axioms power_modAt
#print axioms powerTraceResidue_eq_of_modAt

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
