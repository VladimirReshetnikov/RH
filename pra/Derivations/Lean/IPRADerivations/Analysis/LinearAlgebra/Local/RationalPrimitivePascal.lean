import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeOrbitPrefix

/-! # The penultimate Pascal row and sums of geometric sums

For p = q+2, let Aₖ be the first k terms of (I−U)^q and Sₖ the
geometric sum of length k. Pascal's rule gives Aₖ₊₁ ≡ U Aₖ + Sₖ₊₁.
The sum Bₖ of the geometric sums of lengths below k thus satisfies
Aₖ + Bₖ₊₁ ≡ (k+1) Sₖ. At k=p−1 the right hand side vanishes.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBinomialPower (partialSum subst_partialSum sum_pascal expansion)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq
  matAdd_zero_left matAdd_zero_right matAdd_neg_cancel matNeg subst_matNeg matMul_zero_right)
open RationalCyclicAction (power orbitSum subst_orbitSum orbit_zero orbit_integral
  primitive subst_primitive primitive_succ primitive_zero prefix_identity diff_apply exchange)
open RationalDivision (rationalEq_refl)
open RationalLocalExceptional (matMul_add_right matMul_neg_left scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_left
  scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalNaturalScaling (scale_succ)
open RationalPascal (orbit_prepend)

local notation "δ" => RationalCyclicAction.difference

variable {n : ℕ} {Γ : List (Fm PTm n)} {U m p q k : PTm n}

theorem primitive_prepend (U m k : PTm n) :
    Γ ⊢[PRAAx] matEq (primitive U m (succ k))
      (matAdd (matMul U (primitive U m k) m m m) (scaleMat (natCode k) (identityMat m) m m) m m)
        m m := by
  ipra_rw [primitive_succ] using [subst_matEq]
  apply matEq_symm
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm (prefix_identity U m k))) ?_
  refine matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) (matAdd_congr_matEq ?_ (matEq_refl _ _ _))
  exact matEq_trans (matAdd_comm _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (diff_apply _ _ _ _) (matEq_refl _ _ _)) (matAdd_sub_cancel _ _ _ _))

theorem scaled_prepend (U m k a : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (matMul U (scaleMat a (orbitSum U m k) m m) m m m)
      (scaleMat a (identityMat m) m m) m m) (scaleMat a (orbitSum U m (succ k)) m m) m m := by
  refine matEq_trans (matAdd_comm _ _ _ _) ?_
  refine matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (scaleMat_mul_left _ _ _ _ _ _)) ?_
  exact matEq_trans (matEq_symm (scaleMat_add _ _ _ _ _))
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (orbit_prepend _ _ _)))

theorem partial_prepend (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) (hk : Γ ⊢[PRAAx] le k (succ q)) :
    let A := partialSum (matNeg U m m) m q
    Γ ⊢[PRAAx] sameMod p (A (succ k))
      (matAdd (matMul U (A k) m m m) (orbitSum U m (succ k)) m m) m m := by
  have h := (prime_partial_sum hp u size hk).andE₂
  have e := matEq_trans (sum_pascal (Γ := Γ) (matNeg U m m) m q k)
    (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_neg_left _ _ _ _ _))
  have b := same_trans hp (same_of_equal hp (matEq_symm e)) h
  refine same_trans hp (same_of_equal hp (matEq_symm (matAdd_sub_cancel _
    (matMul U (partialSum (matNeg U m m) m q k) m m m) m m))) ?_
  exact same_trans hp (same_add hp b (same_of_equal hp (matEq_refl _ _ _)))
    (same_of_equal hp (matAdd_comm _ _ _ _))

theorem primitive_row_step (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) (hk : Γ ⊢[PRAAx] le k (succ q))
    (ih : Γ ⊢[PRAAx] sameMod p (matAdd (partialSum (matNeg U m m) m q k)
      (primitive U m (succ k)) m m) (scaleMat (natCode (succ k)) (orbitSum U m k) m m) m m) :
    Γ ⊢[PRAAx] sameMod p (matAdd (partialSum (matNeg U m m) m q (succ k))
      (primitive U m (succ (succ k))) m m)
      (scaleMat (natCode (succ (succ k))) (orbitSum U m (succ k)) m m) m m := by
  have step := same_add hp (partial_prepend hp u size hk)
    (same_of_equal hp (primitive_prepend U m (succ k)))
  refine same_trans hp step (same_trans hp (same_of_equal hp (exchange _ _ _ _ _ _)) ?_)
  refine same_trans hp (same_of_equal hp (matAdd_congr_matEq (matEq_refl _ _ _)
    (matAdd_comm _ _ _ _))) ?_
  refine same_trans hp (same_of_equal hp (matEq_symm (matAdd_assoc _ _ _ _ _))) ?_
  refine same_trans hp (same_add hp ?_ (same_of_equal hp (matEq_refl _ _ _)))
    (same_of_equal hp (scale_succ _ _ _ _))
  refine same_trans hp (same_add hp ?_ (same_of_equal hp (matEq_refl _ _ _)))
    (same_of_equal hp (scaled_prepend _ _ _ _))
  exact same_trans hp (same_of_equal hp (matEq_symm (matMul_add_right _ _ _ _ _ _))) (same_left hp u ih)

theorem primitive_row (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) (hk : Γ ⊢[PRAAx] le k (succ q)) :
    Γ ⊢[PRAAx] sameMod p (matAdd (partialSum (matNeg U m m) m q k)
      (primitive U m (succ k)) m m) (scaleMat (natCode (succ k)) (orbitSum U m k) m m) m m := by
  ipra_binduct_upto k using [subst_sameMod,subst_matAdd,subst_partialSum,subst_matNeg,subst_primitive,
    subst_scaleMat,subst_natCode,subst_orbitSum]
  · ipra_rw [RationalBinomialPower.sum_zero,primitive_succ,primitive_zero,orbit_zero] using
      [subst_sameMod,subst_matAdd,subst_scaleMat]
    exact same_of_equal hp (matEq_trans (matAdd_zero_left _ _ _)
      (matEq_trans (matAdd_zero_left _ _ _) (matEq_symm (scaleMat_one _ _ _))))
  · ipra_step [ih,hj] with [hp,u,size,hk] using [subst_prime,subst_integralRect,subst_sameMod,
      subst_matAdd,subst_partialSum,subst_matNeg,subst_primitive,subst_scaleMat,subst_natCode,
      subst_orbitSum]
    exact primitive_row_step hp u size (le_trans (le_of_lt hj) hk) ih

theorem primitive_congruence (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] integralRect p U m m)
    (size : Γ ⊢[PRAAx] p ≐ succ (succ q)) :
    Γ ⊢[PRAAx] sameMod p (primitive U m p) (matNeg (power (δ U m) m q) m m) m m := by
  have h := primitive_row hp u size (le_refl _)
  ipra_rw [← size] at h using [subst_sameMod,subst_matAdd,subst_primitive,subst_scaleMat,subst_natCode]
  have b := scaled_bound one hp (orbit_integral _ _ _ (succ q) hp u)
  ipra_rw [pPow_one] at b using [subst_bound,subst_scaleMat]
  have y := from_difference hp h b
  refine of_equal hp (sub_of_sum ?_) y
  refine matEq_trans (matAdd_congr_matEq (matEq_trans (matAdd_comm _ _ _ _)
    (matAdd_congr_matEq (matEq_refl _ _ _) (expansion _ _ _))) (matEq_refl _ _ _)) ?_
  exact matEq_trans (matAdd_assoc _ _ _ _ _) (matEq_trans
    (matAdd_congr_matEq (matEq_refl _ _ _) (matAdd_neg_cancel _ _ _)) (matAdd_zero_right _ _ _))

#print axioms primitive_prepend
#print axioms partial_prepend
#print axioms primitive_row
#print axioms primitive_congruence

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
