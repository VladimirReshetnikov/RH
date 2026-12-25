import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBaseWrap
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ReductionPower
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKrylovReading
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveSeedPeriod

/-! # The reduced power relation for the cyclotomic generator -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open GRH.SpreadNeighborTraceReduction (reduction_reproduces)
open ModularArithmetic (primitivePeriod primitive_step_order)
open ModularArithmetic.Jacobi (wrapReadings)
open Totient (phi phi_le_self)
open TotientCorollaries (phi_lt)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (matMul identityMat)
open RationalMatrixValuation (modAt)
open RationalMetricGraph (evaluationRow)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P p W : PTm n}

theorem lastPower_modAt (hp : Γ ⊢[PRAAx] Primes.prime p)
    (nd : Γ ⊢[PRAAx] neg (dvd p P)) (hd : Γ ⊢[PRAAx] lt one (phi P))
    (root : Γ ⊢[PRAAx] primitivePeriod p W P) :
    Γ ⊢[PRAAx] modAt p one (matMul (evaluationRow W (phi P)) (lastPower P) one (phi P) one)
      (scaleMat (natCode (pw W (phi P))) (identityMat one) one one) one one := by
  have large := le_trans hd (phi_le_self P)
  exact lastPower_modAt_of_reproduces hp nd hd root
    (reduction_reproduces (le_trans Common.one_le_two hp.andE₁)
      (le_trans Common.one_le_two large) (phi_lt large))

theorem lastPower_readings {h : PTm n} (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred p ≐ h*P)
    (nd : Γ ⊢[PRAAx] neg (dvd p P)) (hd : Γ ⊢[PRAAx] lt one (phi P)) :
    Γ ⊢[PRAAx] wrapReadings p h P (lastPower P) (phi P) := by
  unfold wrapReadings
  ipra_enter [_hu,unit] with [hp,hh,level,nd,hd] using
    [Fermat.subst_prime,dvd,phi,subst_lastPower,↓Gcd.subst_gcd]
  exact lastPower_modAt hp nd hd (primitive_step_order hp hh level unit)

#print axioms lastPower_modAt
#print axioms lastPower_readings

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
