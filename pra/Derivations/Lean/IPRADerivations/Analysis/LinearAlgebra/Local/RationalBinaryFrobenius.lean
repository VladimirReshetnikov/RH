import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDifferenceFrobenius

/-! # The Frobenius congruence for differences modulo two -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalCyclicAction (power power_integral power_zero power_succ power_mul subst_power orbitSum
  difference_integral subst_difference)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U h : PTm n}

local notation "δ" => RationalCyclicAction.difference

open RationalBlockTriangular (matAdd matAdd_assoc matAdd_comm matAdd_congr_matEq matAdd_zero_left
  subst_matAdd)
open RationalCyclicAction (orbit_succ orbit_zero subst_orbitSum)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)
open RationalNaturalScaling (scale_zero scale_succ)

theorem orbit_two (U h : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum U h two) (matAdd (identityMat h) U h h) h h := by
  ipra_rw [orbit_succ,orbit_succ,orbit_zero,power_succ,power_zero] using
    [subst_matEq,subst_matAdd,subst_matMul,subst_orbitSum,subst_power]
  exact matAdd_congr_matEq (matAdd_zero_left _ _ _) (matMul_id_right _ _ _)


theorem doubled (hp : Γ ⊢[PRAAx] prime two) (u : Γ ⊢[PRAAx] integralRect two U h h) :
    Γ ⊢[PRAAx] bound two (matAdd U U h h) h h (ZT.ofNat one) := by
  have val := scaled_bound one hp u
  ipra_rw [pPow_one] at val using [subst_bound,subst_scaleMat]
  have oneU := matEq_trans (matAdd_congr_matEq (scale_zero (Γ := Γ) U h h) (matEq_refl U h h))
    (matAdd_zero_left _ _ _)
  exact of_equal hp (matEq_trans (matAdd_congr_matEq
    (matEq_trans (matEq_symm oneU) (scale_succ zero U h h)) (matEq_refl _ _ _))
    (scale_succ one U h h)) val

theorem orbit_pair (hp : Γ ⊢[PRAAx] prime two) (u : Γ ⊢[PRAAx] integralRect two U h h) :
    Γ ⊢[PRAAx] sameMod two (δ U h) (orbitSum U h two) h h := by
  refine reverse_difference hp (of_equal hp (sub_of_sum ?_) (doubled hp u))
  refine matEq_trans (matAdd_comm _ _ _ _) (matEq_trans (matEq_symm (matAdd_assoc _ _ _ _ _)) ?_)
  exact matEq_trans (matAdd_congr_matEq (matAdd_sub_cancel _ _ _ _) (matEq_refl _ _ _))
    (matEq_symm (orbit_two _ _))

theorem frobenius_from_prefix {m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (u : Γ ⊢[PRAAx] integralRect p U h h) (size : Γ ⊢[PRAAx] p ≐ succ m)
    (step : Γ ⊢[PRAAx] sameMod p (power (δ U h) h m) (orbitSum U h p) h h) :
    Γ ⊢[PRAAx] sameMod p (power (δ U h) h p) (δ (power U h p) h) h h := by
  have d := difference_integral _ _ _ hp u
  have l := same_mul hp d (power_integral _ _ _ _ hp d) (same_of_equal hp (matEq_refl _ _ _)) step
  refine same_trans hp (same_of_equal hp ?_) (same_trans hp l (same_of_equal hp
    (geometric_difference _ _ _)))
  ipra_rw [size,power_succ] using [subst_matEq,subst_power]
  exact matEq_refl _ _ _

theorem binary_frobenius (h : PTm n) (hp : Γ ⊢[PRAAx] prime two) :
    Γ ⊢[PRAAx] frobeniusAt two h := by
  unfold frobeniusAt
  ipra_enter [u] with [hp] using [subst_prime,subst_integralRect,subst_sameMod,subst_power,
    subst_difference]
  exact frobenius_from_prefix hp u (.eqRefl two)
    (same_trans hp (same_of_equal hp (power_one _ _)) (orbit_pair hp u))

#print axioms frobenius_from_prefix
#print axioms binary_frobenius

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
