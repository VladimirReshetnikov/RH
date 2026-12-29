import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricBaseChoice
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePeriodCollision
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricFixedPoint
import IPRADerivations.Core.InductTactics

/-! # Distinct Frobenius exponents after powering

For a suitable base q, the first r powers of q remain distinct
modulo q^r − 1 after multiplication by any power of ℓ. A collision
would force the full geometric sum to divide that power of ℓ. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open Primes (prime)
open OrderPower (cong_m N_ge_one)
open PrimePeriodCollision (fixed_of_collision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q r ℓ w i j : PTm n}

theorem collision_divisor (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] prime r)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j r)
    (hit : Γ ⊢[PRAAx] rem (w*pw q i) (monus (pw q r) one) ≐ rem (w*pw q j) (monus (pw q r) one)) :
    Γ ⊢[PRAAx] dvd (series q r) w := by
  have m := prime_eq_succ_pred hr
  exact fixed_divisor hq (fixed_of_collision r _ q w i j hr (Common.one_le_of_pos (N_ge_one hq m))
    (cong_m hq m) hij hj hit)

theorem separate_powers (u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hr : Γ ⊢[PRAAx] prime r) (hp : Γ ⊢[PRAAx] prime ℓ)
    (good : Γ ⊢[PRAAx] suitable q r ℓ) (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j r) :
    let M := monus (pw q r) one
    Γ ⊢[PRAAx] neg (rem (pw ℓ u*pw q i) M ≐ rem (pw ℓ u*pw q j) M) :=
  .impI ((avoidsPowers_at u hp.wk good.andE₂.wk).impE
    (collision_divisor hq.wk hr.wk hij.wk hj.wk .hyp0))

/-- One choice of base works simultaneously for all powers of the exceptional prime. -/
def poweredOrbits (q r ℓ : PTm n) :=
  let a := Syn.shift (Syn.shift (Syn.shift q))
  let d := Syn.shift (Syn.shift (Syn.shift r))
  let e := Syn.shift (Syn.shift (Syn.shift ℓ))
  let m := monus (pw a d) one
  let v := pw e (var 2)
  Fm.all (Fm.all (Fm.all (lt (var 1) (var 0) ⟶ lt (var 0) d ⟶
    neg (rem (v*pw a (var 1)) m ≐ rem (v*pw a (var 0)) m))))

ipra_subst poweredOrbits [Syn.shift_subst,Syn.subst_shift]

theorem poweredOrbits_at (u : PTm n) (h : Γ ⊢[PRAAx] poweredOrbits q r ℓ)
    (hij : Γ ⊢[PRAAx] lt i j) (hj : Γ ⊢[PRAAx] lt j r) :
    let M := monus (pw q r) one
    Γ ⊢[PRAAx] neg (rem (pw ℓ u*pw q i) M ≐ rem (pw ℓ u*pw q j) M) := by
  ipra_elims h at [u,i,j] with [hij,hj] using [poweredOrbits]

theorem powered_orbits (hq : Γ ⊢[PRAAx] le two q) (hr : Γ ⊢[PRAAx] prime r)
    (hp : Γ ⊢[PRAAx] prime ℓ) (good : Γ ⊢[PRAAx] suitable q r ℓ) :
    Γ ⊢[PRAAx] neg (q ≐ ℓ) ⋏ poweredOrbits q r ℓ := by
  refine .andI good.andE₁ ?_
  unfold poweredOrbits
  ipra_enter [hij,hj] with [hq,hr,hp,good] using [Fermat.subst_prime,subst_suitable]
  exact separate_powers (var 2) hq hr hp good hij hj

#print axioms poweredOrbits_at
#print axioms powered_orbits
#print axioms collision_divisor
#print axioms separate_powers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
