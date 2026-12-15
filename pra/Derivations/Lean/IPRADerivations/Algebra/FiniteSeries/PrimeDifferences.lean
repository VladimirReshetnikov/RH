import IPRADerivations.Algebra.FiniteSeries.CyclicConstant
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.FactorialSteps

/-! # The cyclic difference product at a variable period

Run through the integers from 1 to the requested bound. At each
prime divisor p of m, replace the running value A by A − A X^(m/p).
The period, bound and base are internal to the arithmetic theory. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_of_prime isP_01 prime_of_isP)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select select_zero select_one subst_select)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_divisor_mask (m p : PTm n) (hp : Γ ⊢[PRAAx] prime p) (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] inst2 eB p m ≐ one := by
  rw [inst2_e]
  exact (congrMul (isP_of_prime hp) (eqb_of_eq div)).eqTrans (one_mul _)

theorem prime_divisor_cases (m p : PTm n) :
    Γ ⊢[PRAAx] (inst2 eB p m ≐ zero) ⋎ (prime p ⋏ dvd p m) := by
  rw [inst2_e]
  ipra_rcases (isP_01 p) as no | yes
  · exact .orI₁ (mul_eq_zero_of_left no)
  · ipra_rcases (zero_or_succ (rem m p)) as div | miss with [yes]
    · exact .orI₂ (.andI (prime_of_isP yes) div)
    · exact .orI₁ (mul_eq_zero_of_right (eqb_of_ne (.impI (succ_ne_zero' _ (miss.wk.eqSymm.eqTrans Prf.hyp0)))))

variable [Coefficients]

def differenceFactor (q F R S X m p A : PTm n) :=
  select (inst2 eB p m) A
    (coeffAdd q F A (coeffScale q F (pred q) (coeffMul q F R S A (coeffPower q F R S X (quo m p)))))
omit [Coefficients] in
ipra_subst differenceFactor [subst_select,subst_inst2,subst_coeffAdd,subst_coeffScale,subst_coeffMul,
  subst_coeffPower,quo]

private def seed : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  coeffUnit (fstT a) (sndT a) (fstT b) (sndT b)

private def update : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  differenceFactor (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (succ (var 0)) (var 1)

def primeDifferences (q F R S X m i : PTm n) :=
  ap2 (rec2 seed update) i (pairT (pairT (pairT q F) (pairT R S)) (pairT X m))
omit [Coefficients] in
ipra_subst primeDifferences [subst_ap2,subst_pairT]

theorem prime_differences_zero (q F R S X m : PTm n) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m zero ≐ coeffUnit q F R S := by
  refine (rec2_zero seed update _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 seed (pairT (pairT (pairT q F) (pairT R S)) (pairT X m)) ≐ _
  ipra_eval [inst1,seed,subst_coeffUnit]

theorem prime_differences_succ (q F R S X m i : PTm n) :
    Γ ⊢[PRAAx] primeDifferences q F R S X m (succ i) ≐
      differenceFactor q F R S X m (succ i) (primeDifferences q F R S X m i) := by
  refine (rec2_succ seed update i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 update i (primeDifferences q F R S X m i)
    (pairT (pairT (pairT q F) (pairT R S)) (pairT X m)) ≐ _
  ipra_eval [update,subst_differenceFactor]

theorem difference_skip (q F R S X m p A : PTm n) (no : Γ ⊢[PRAAx] inst2 eB p m ≐ zero) :
    Γ ⊢[PRAAx] differenceFactor q F R S X m p A ≐ A :=
  select_zero _ _ _ no

theorem difference_take (q F R S X m p A : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (div : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] differenceFactor q F R S X m p A ≐
      coeffAdd q F A (coeffScale q F (pred q) (coeffMul q F R S A (coeffPower q F R S X (quo m p)))) :=
  select_one _ _ _ (prime_divisor_mask m p hp div)

#print axioms prime_divisor_mask
#print axioms prime_divisor_cases
#print axioms prime_differences_zero
#print axioms prime_differences_succ
#print axioms difference_skip
#print axioms difference_take

end LeanProofs.IPRA.Algebra.FiniteSeries
