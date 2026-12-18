import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalIntegralMultiplicationMatrix
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIteration

/-! # Cyclic operators from elements of a monic algebra

A certificate that an element raised to N reduces to the constant
one gives period N for its multiplication matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalCyclicAction (power power_zero matEq_of_lift iterate_power)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegralCompanion (rows)
open RationalMatrixAlgebra
open RationalMonicConstant (constant)
open RationalMonicIteration (iterate shape start)
open RationalMonicPowerAction (powered)
open RationalMonicRepresentation (represented)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open RationalSquareComposition (trans symm compose lift_product)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p F G H m i : PTm n}

theorem integral (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (f : Γ ⊢[PRAAx] rows p F m) (g : Γ ⊢[PRAAx] rows p G m) :
    Γ ⊢[PRAAx] integralRect p (multiplicationMatrix F G m) m m :=
  integralRect_of_integralMatrix (RationalIntegralMultiplicationMatrix.matrix _ _ _ _ hp hm hf hg f g)

theorem product_action (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F (productRemainder F G H m) m)
      (matMul (multiplicationMatrix F G m) (multiplicationMatrix F H m) m m m) m m := by
  let A := multiplicationMatrix F G m
  let B := multiplicationMatrix F H m
  let C := multiplicationMatrix F (productRemainder F G H m) m
  have rep := represented F (productRemainder F G H m) m hm hf (product_remainder_shape F G H m)
  have s := trans rep (RationalMonicAction.product F G H m hm len hf)
  have t := trans (lift_product A B m)
    (compose (represented F G m hm hf hg) (represented F H m hm hf hh))
  have v := matEq_of_lift (A := C) (B := RationalMatrixProductDeterminant.product A B m)
    (m := m) (trans s (symm t))
  exact matEq_trans v (matEq_symm (matEq_matMul_product A B m))

theorem power_action (i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F (iterate F G m scalarOne i) m)
      (power (multiplicationMatrix F G m) m i) m m := by
  let A := multiplicationMatrix F G m
  let B := multiplicationMatrix F (iterate F G m scalarOne i) m
  have s := represented F (iterate F G m scalarOne i) m hm hf (shape F G m scalarOne i)
  have t := powered F G m i hm len hf hg
  have v := matEq_of_lift (A := B) (B := RationalWeightedPower.operator A m i)
    (m := m) (trans s t)
  exact matEq_trans v (iterate_power A m i)

theorem unit_action (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F (constant scalarOne m) m) (identityMat m) m m := by
  have h := power_action zero hm len hf (RationalMonicConstant.shape (Γ := Γ) scalarOne m)
  ipra_rw [start F (constant scalarOne m) m scalarOne,power_zero] at h using [subst_matEq,subst_multiplicationMatrix]
  exact h

theorem period (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (h : Γ ⊢[PRAAx] iterate F G m scalarOne i ≐ constant scalarOne m) :
    Γ ⊢[PRAAx] matEq (power (multiplicationMatrix F G m) m i) (identityMat m) m m := by
  refine matEq_trans (matEq_symm (power_action i hm len hf hg)) ?_
  ipra_rw [h] using [subst_matEq,subst_multiplicationMatrix]
  exact unit_action hm len hf

#print axioms integral
#print axioms product_action
#print axioms power_action
#print axioms period

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
