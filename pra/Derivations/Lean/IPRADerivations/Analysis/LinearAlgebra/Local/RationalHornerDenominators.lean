import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarHornerIntegral
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity

/-! # Clearing the coefficients of a rational Horner polynomial

The maximum of the local clearing exponents covers every coefficient,
including the leading one. Any larger exponent also works, so trace
separation and denominator clearing can use a common depth. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.RangeMaximum (mx subst_mx le_mx)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixValuation (pPow_code)
open RationalPrimeSumFloor (scale_iff)
open RationalPrimeValuationOrder (clearExp subst_clearExp clearExp_le_iff_atLeast)
open RationalSignedInteger (natCode subst_natCode)
open RationalSumLinearity (scaledBody scaled_term)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p d y a i : PTm n}

private def coefficientClear (F : PTm 2) : PTm 2 :=
  clearExp (fstT (var 1)) (inst2 F (var 0) (sndT (var 1)))

def coefficientDepth (F : PTm 2) (p d y : PTm n) :=
  mx (coefficientClear F) (succ d) (pairT p y)

ipra_subst coefficientDepth [subst_mx,subst_pairT]

theorem clearExp_le_coefficientDepth (F : PTm 2) (p y : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) :
    Γ ⊢[PRAAx] le (clearExp p (inst2 F i y)) (coefficientDepth F p d y) := by
  refine le_congr ?_ (.eqRefl _) (le_mx (coefficientClear F) (x := pairT p y) hi)
  ipra_eval! [coefficientClear,subst_clearExp,subst_inst2]

theorem scaled_coefficientsIntegral (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] le (coefficientDepth F p d y) a) :
    Γ ⊢[PRAAx] coefficientsIntegral (scaledBody F) p d (pairT (natCode (pw p a)) y) := by
  unfold coefficientsIntegral
  ipra_enter [hi] with [hp,h] using [subst_prime,subst_coefficientDepth,subst_integral,
    subst_inst2,subst_pairT,subst_natCode,subst_ap2]
  ipra_scope i _ Δ shifting [p,a,y]
  have bound := le_trans (clearExp_le_coefficientDepth F p' y' hi) h
  have e : Δ ⊢[PRAAx] inst2 (scaledBody F) i (pairT (natCode (pw p' a')) y') ≐
      multiply (natCode (pw p' a')) (inst2 F i y') := scaled_term F i (natCode (pw p' a')) y'
  ipra_rw [e,← pPow_code p' a'] using [subst_integral,subst_multiply]
  exact (scale_iff p' (inst2 F i y') ⟨zero,a'⟩ hp).iffMp
    ((clearExp_le_iff_atLeast p' _ a').iffMp bound)

#print axioms clearExp_le_coefficientDepth
#print axioms scaled_coefficientsIntegral

end LeanProofs.IPRA.Analysis.RationalMatrixHorner
