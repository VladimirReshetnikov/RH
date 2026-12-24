import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient
import IPRADerivations.Combinatorics.NewtonBernoulliReflection

/-! # Endpoint values of the integral Newton coefficient

Shifting a positive power sum by one index adds the final power
and removes zero. In degree at least two this changes only the
remainder. Consequently all odd degrees above one vanish at zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shift_powerSum (N k m : PTm n) :
    Γ ⊢[PRAAx] powerSum N (succ k) N m ≐ powerSum N (succ k) zero m + pw (m*N) (succ k) := by
  ipra_induct m using [subst_powerSum,pw,subst_ap2]
  · have z : Γ ⊢[PRAAx] pw (zero*N) (succ k) ≐ zero :=
      (pw_succ _ _).eqTrans ((congrMul (.eqRefl _) (zero_mul N)).eqTrans (mul_zero _))
    ipra_lc natEq (powerSum_zero (Γ := Γ) N (succ k) N) -
      natEq (powerSum_zero (Γ := Γ) N (succ k) zero) - natEq z
  ipra_step [ih] using [subst_powerSum,pw,subst_ap2]
  exact advance _ _ _ ih
where
  advance {l : ℕ} {Δ : List (Fm PTm l)} (N k m : PTm l)
      (h : Δ ⊢[PRAAx] powerSum N k N m ≐ powerSum N k zero m + pw (m*N) k) :
      Δ ⊢[PRAAx] powerSum N k N (succ m) ≐ powerSum N k zero (succ m) + pw (succ m*N) k := by
    have e : Δ ⊢[PRAAx] N + m*N ≐ succ m*N := by ipra_ring
    ipra_lc natEq (powerSum_succ (Γ := Δ) N k N m) + natEq h -
      natEq (powerSum_succ (Γ := Δ) N k zero m) +
      natEq (congrAp2 powF (.eqRefl k) e) - natEq (congrAp2 powF (.eqRefl k) (zero_add (Γ := Δ) (m*N)))

private theorem shift_expansion (N k m : PTm n) :
    let d := succ (succ k)
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (succ d) * powerSum N d N m))
      (expansion m (beta N d zero) (remainder N d zero m +
        ZT.ofNat (fact (succ d) * pw (m*N) k * (N*N)))) := by
  intro d
  have e : Γ ⊢[PRAAx] pw (m*N) d ≐ pw (m*N) k * (m*N) * (m*N) :=
    (pw_succ _ _).eqTrans (congrMul (pw_succ _ _) (.eqRefl _))
  ipra_lc [expansion,d] 𝔞 (fact (succ d)) *
    (natEq (shift_powerSum (Γ := Γ) N (succ k) m) + natEq e) +
    ZT.toZ_eq (powerSum_expansion (Γ := Γ) N d zero m)

theorem endpoints (N k : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (beta N (succ (succ k)) N) (beta N (succ (succ k)) zero) := by
  let d := succ (succ k)
  let m := succ (zabs (beta N d N - beta N d zero))
  exact Algebra.IntegerLinearTerm.compare (powerSum_expansion N d N m)
    (shift_expansion N k m) (ZT.derive rfl) (le_refl m)

theorem zero_odd (N k : PTm n) (odd : Γ ⊢[PRAAx] par (succ (succ k)) ≐ one) :
    Γ ⊢[PRAAx] ZT.eq (beta N (succ (succ k)) zero) (ZT.ofNat zero) := by
  have reflected := reflection_odd (zero_le N) odd
  ipra_rw [monus_zero N] at reflected using [subst_beta]
  change Γ ⊢[PRAAx] ZT.eq (beta N (succ (succ k)) N) (-(beta N (succ (succ k)) zero)) at reflected
  apply zt_mul_eq_cancel_nat_left Common.one_le_two
  ipra_zlc reflected - endpoints (Γ := Γ) N k

#print axioms shift_powerSum
#print axioms endpoints
#print axioms zero_odd

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
