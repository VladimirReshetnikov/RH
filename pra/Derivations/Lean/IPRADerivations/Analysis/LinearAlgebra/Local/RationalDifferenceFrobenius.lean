import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerCongruence

/-! # Iterating the Frobenius congruence for a cyclic difference -/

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

def frobeniusAt (p h : PTm n) :=
  let q := Syn.shift p
  let k := Syn.shift h
  Fm.all (integralRect q (var 0) k k ⟶
    sameMod q (power (δ (var 0) k) k q) (δ (power (var 0) k q) k) k k)

ipra_subst frobeniusAt [subst_integralRect,subst_sameMod,subst_power,subst_difference,
  RationalMatrixAlgebra.subst_up_shift]

theorem frobenius_apply (f : Γ ⊢[PRAAx] frobeniusAt p h) (u : Γ ⊢[PRAAx] integralRect p U h h) :
    Γ ⊢[PRAAx] sameMod p (power (δ U h) h p) (δ (power U h p) h) h h := by
  ipra_elim f at U with [u] using [frobeniusAt,subst_integralRect,subst_sameMod,subst_power,
    subst_difference]

theorem power_one (A h : PTm n) : Γ ⊢[PRAAx] matEq (power A h one) A h h := by
  ipra_rw [power_succ,power_zero] using [subst_matEq,subst_matMul]
  exact matMul_id_right _ _ _

theorem frobenius_step (s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] frobeniusAt p h) (u : Γ ⊢[PRAAx] integralRect p U h h)
    (ih : Γ ⊢[PRAAx] sameMod p (power (δ U h) h s) (δ (power U h s) h) h h) :
    Γ ⊢[PRAAx] sameMod p (power (δ U h) h (p*s)) (δ (power U h (p*s)) h) h h := by
  have v := power_integral _ _ _ s hp u
  have a := power_integral _ _ _ s hp (difference_integral _ _ _ hp u)
  refine same_trans hp (same_of_equal hp (matEq_symm (power_mul _ _ _ _)))
    (same_trans hp (same_power p hp a (difference_integral _ _ _ hp v) ih)
      (same_trans hp (frobenius_apply f v) (same_of_equal hp ?_)))
  exact matSub_congr_matEq (matEq_refl _ _ _) (power_mul _ _ _ _)

theorem frobenius_iterate (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] frobeniusAt p h) (u : Γ ⊢[PRAAx] integralRect p U h h) :
    Γ ⊢[PRAAx] sameMod p (power (δ U h) h (pw p e)) (δ (power U h (pw p e)) h) h h := by
  ipra_binduct e using [subst_sameMod,subst_power,subst_difference]
  · ipra_rw [pw_zero] using [subst_sameMod,subst_power,subst_difference]
    exact same_of_equal hp (matEq_trans (power_one _ _)
      (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (power_one _ _))))
  · ipra_step [ih] with [hp,f,u] using [subst_prime,subst_frobeniusAt,subst_integralRect,
      subst_sameMod,subst_power,subst_difference]
    ipra_scope i sh _
    ipra_rw [pw_succ,mul_comm (pw (sh p) i) (sh p)] using [subst_sameMod,subst_power,subst_difference]
    exact frobenius_step _ hp f u ih

theorem bound_of_orbit (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] frobeniusAt p h) (u : Γ ⊢[PRAAx] integralRect p U h h)
    (sum : Γ ⊢[PRAAx] matEq (orbitSum (power U h (pw p e)) h p) (zeroMat h h) h h) :
    Γ ⊢[PRAAx] bound p (power (δ U h) h (p*pw p e)) h h (ZT.ofNat one) := by
  have step := frobenius_step _ hp f u (frobenius_iterate e hp f u)
  refine from_difference hp step (of_equal hp ?_ (zero_bound _ _ _ _))
  exact matEq_trans (matSub_congr_matEq (matEq_refl _ _ _) (matEq_symm (power_mul _ _ _ _)))
    (matEq_trans (matEq_symm (geometric_difference _ _ _)) (matEq_trans
      (matMul_congr_right _ _ _ _ sum) (matMul_zero_right _ _ _ _)))

#print axioms frobenius_iterate
#print axioms bound_of_orbit

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
