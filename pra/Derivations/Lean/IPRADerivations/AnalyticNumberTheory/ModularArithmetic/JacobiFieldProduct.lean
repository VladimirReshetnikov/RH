import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFieldEigenvalue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiMatrixProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerOrbit

/-! # Exact Jacobi product in a represented field

Let T be an integral multiplication matrix of period M. A single
left eigenvector at the chosen residue modulo q suffices. Choose
precision from the putative error J C − qI, form the weighted orbit
at that precision, then apply the field test. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open TeichmullerWeights (sum_regular test_spec)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalCyclicAction (power)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalIntegralRepresentation (scalarPrecision_pos scalar_of_acts)
open RationalLocalInversion (scaleMat)
open RationalLocalModuleLength (peDivRect)
open RationalMatrixAlgebra
open RationalMatrixValuation (modAt)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (inRegAlg inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q j h M v E e T m L s : PTm n}

theorem field_product (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hm : Γ ⊢[PRAAx] le two M) (unit : Γ ⊢[PRAAx] gcd v M ≐ one)
    (hj : Γ ⊢[PRAAx] neg (dvd M j)) (next : Γ ⊢[PRAAx] neg (dvd M (succ j)))
    (field : Γ ⊢[PRAAx] isRatField E e m) (reg : Γ ⊢[PRAAx] inRegAlg E e m T)
    (ht : Γ ⊢[PRAAx] integerRect T m m)
    (period : Γ ⊢[PRAAx] matEq (power T m M) (identityMat m) m m)
    (hl : Γ ⊢[PRAAx] integralRect q L s m) (live : Γ ⊢[PRAAx] neg (peDivRect q one L s m))
    (eigen : Γ ⊢[PRAAx] modAt q one (matMul L T s m m)
      (scaleMat (natCode (pw (primitiveSeed q) h)) L s m) s m) :
    Γ ⊢[PRAAx] matEq (matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m)
      (scaleMat (natCode q) (identityMat m) m m) m m := by
  let P := matMul (jacobiMatrix q j v T m) (companionMatrix q j v T m) m m m
  have alg := field.andE₁.andE₁
  have act : Γ ⊢[PRAAx] inRegAlg E e m P :=
    inRegAlg_mul alg (sum_regular _ _ _ _ _ alg reg) (sum_regular _ _ _ _ _ alg reg)
  have hk := scalarPrecision_pos (Γ := Γ) q P m q
  have test := test_spec hq hk (le_trans Common.one_le_two hm) level
    (integral_of_integer hq ht) period hl live eigen
  exact scalar_of_acts field act hq test.andE₂.andE₁
    (product_acts hq hk hh level hm unit hj next ht test.andE₁ test.andE₂.andE₂)

#print axioms field_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
