import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKrylovIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLargePrimeEquality
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowDetection

/-! # Certifying a power relation at one split prime

The discrepancy between T^m X and Jw depends only on the rational
data. A prime above the numerator bound for this fixed discrepancy
turns agreement on all unit rows into exact equality. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open Totient (phi)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power subst_power power_integral)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalKrylovMatrix (krylov subst_krylov krylov_integral)
open RationalMatrixAlgebra
open RationalMatrixValuation (differenceHeight subst_differenceHeight exact_of_modAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m H w : PTm n}

def relationHeight (T X w m : PTm n) :=
  differenceHeight (matMul (power T m m) X m m one) (matMul (krylov T X m) w m m one) m one

def relationRows (q M H T X w m : PTm n) :=
  unitAgreement q M H (matMul (power T m m) X m m one) (matMul (krylov T X m) w m m one) m one

ipra_subst relationHeight [subst_differenceHeight,subst_matMul,subst_power,subst_krylov]
ipra_subst relationRows [subst_unitAgreement,subst_matMul,subst_power,subst_krylov]

theorem exact_relation (hq : Γ ⊢[PRAAx] prime q) (hh : Γ ⊢[PRAAx] le one h)
    (level : Γ ⊢[PRAAx] pred q ≐ h*M) (size : Γ ⊢[PRAAx] le m (phi M))
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (hw : Γ ⊢[PRAAx] integralRect q w m one)
    (rows : Γ ⊢[PRAAx] splitRows q h M T m H) (norm : Γ ⊢[PRAAx] normalized q M H X m)
    (large : Γ ⊢[PRAAx] lt (relationHeight T X w m) q)
    (agree : Γ ⊢[PRAAx] relationRows q M H T X w m) :
    Γ ⊢[PRAAx] matEq (matMul (power T m m) X m m one)
      (matMul (krylov T X m) w m m one) m one := by
  have it := integral_of_integer hq ht
  have ia := integralRect_matMul _ _ _ _ _ _ hq (power_integral _ _ _ m hq it) hx
  have ib := integralRect_matMul _ _ _ _ _ _ hq (krylov_integral hq it hx) hw
  exact exact_of_modAt hq large (detect_rows hq hh level size ht hx rows norm ia ib agree)

#print axioms subst_relationHeight
#print axioms subst_relationRows
#print axioms exact_relation

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
