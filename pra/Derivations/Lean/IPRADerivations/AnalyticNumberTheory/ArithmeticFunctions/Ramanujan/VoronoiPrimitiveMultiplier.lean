import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.VoronoiResidue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimitiveResidue
import IPRADerivations.Core.PredecessorBounds

/-! # A Voronoi multiplier with primitive residue at a large prime

Solve N u ≡ g − 1 modulo p for a primitive residue g, then take
c = 1 + N (u + p). Adding p ensures c ≥ 2. The same c works at
every exponent strictly between zero and p − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Voronoi

open_ipra
open ModularArithmetic (primitiveSeed subst_primitiveSeed primitive_seed subst_inv)
open PowerResidue (res res_spec)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N p e c k : PTm n}

def primitiveMultiplier (N p : PTm n) :=
  one + N * (res N p (pred p + primitiveSeed p) + p)

ipra_subst primitiveMultiplier [res,rem,subst_ap2,↓subst_inv,subst_primitiveSeed]

theorem primitive_residue (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] prime p)
    (small : Γ ⊢[PRAAx] lt N p) :
    Γ ⊢[PRAAx] rem (primitiveMultiplier N p) p ≐ rem (primitiveSeed p) p := by
  let g := primitiveSeed p
  let u := res N p (pred p + g)
  have cop := Gcd.coprime_symm (gcd_prime hp (Common.not_dvd_of_lt hN small))
  have hu : Γ ⊢[PRAAx] rem (N * (u+p)) p ≐ rem (pred p + g) p :=
    (Division.rem_mul_congr_all (.eqRefl (rem N p)) (rem_add_of_dvd u (dvd_refl p))).eqTrans
      (res_spec hp.andE₁ cop)
  refine (Division.rem_add_congr_all (.eqRefl (rem one p)) hu).eqTrans
    ((rem_of_eq ?_).eqTrans (rem_add_of_dvd g (dvd_refl p)))
  ipra_lc -natEq (Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁))

theorem primitive_power_unit (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] le one c)
    (seed : Γ ⊢[PRAAx] rem c p ≐ rem (primitiveSeed p) p)
    (hk : Γ ⊢[PRAAx] le one k) (short : Γ ⊢[PRAAx] lt k (pred p)) :
    Γ ⊢[PRAAx] gcd (monus (pw c k) one) p ≐ one := by
  have live := lt_congr (.eqRefl _) (congrPred (pw_one p).eqSymm) short
  have nz : Γ ⊢[PRAAx] neg (k ≐ zero) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl _) Prf.hyp0 hk.wk))
  have order := (primitive_seed p hp).andE₂
  have miss : Γ ⊢[PRAAx] neg (rem (pw (primitiveSeed p) k) p ≐ one) := by
    ipra_elim order at k with [live,nz] using [subst_primitiveSeed,pw,rem]
  have pos := Common.pos_of_one_le (le_trans Common.one_le_two hp.andE₁)
  have power := Order.pw_rem_congr pos seed k
  have split := eq_add_of_le (pw_one_le hc k)
  refine Gcd.coprime_symm (gcd_prime hp (.impI (miss.wk.impE ?_)))
  exact power.wk.eqSymm.eqTrans ((rem_of_eq split.wk).eqTrans
    ((rem_add_of_dvd one .hyp0).eqTrans (Euler.rem_small hp.andE₁.wk hp.andE₁.wk)))

theorem primitive_multiplier_spec (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e)
    (hp : Γ ⊢[PRAAx] prime p) (large : Γ ⊢[PRAAx] lt (N+e+num 3) p) :
    let c := primitiveMultiplier N p
    Γ ⊢[PRAAx] le two c ⋏ (rem c N ≐ rem one N) ⋏ (gcd c p ≐ one) ⋏
      (gcd (monus (pw c e) one) p ≐ one) ⋏ (gcd (difference c e) p ≐ one) := by
  intro c
  have seed := primitive_residue hN hp
    (lt_of_le_of_lt (le_trans (le_add_right _ _) (le_add_right _ _)) large)
  have pos := le_trans Common.one_le_two hp.andE₁
  have h₂ : Γ ⊢[PRAAx] le two c := by
    unfold c primitiveMultiplier
    refine le_congr ?_ (.eqRefl _) (add_le_add_left one
      (Common.one_le_mul _ _ hN (le_trans pos (le_add_left _ _))))
    ipra_ring
  have unit : Γ ⊢[PRAAx] gcd c p ≐ one :=
    Gcd.coprime_symm (gcd_prime hp (.impI
      ((primitive_seed p hp).andE₁.wk.impE (seed.wk.eqSymm.eqTrans .hyp0))))
  have short : Γ ⊢[PRAAx] lt (succ e) (pred p) :=
    le_trans (by ipra_le 𝔞 N + 1) (Common.le_pred_of_lt large)
  have hc := le_trans Common.one_le_two h₂
  exact .andI h₂ (.andI (Division.rem_add_mul one N _) (.andI unit (.andI
    (primitive_power_unit hp hc seed he (le_of_lt short))
    (primitive_power_unit hp hc seed (Common.one_le_succ e) short))))

#print axioms subst_primitiveMultiplier
#print axioms primitive_residue
#print axioms primitive_power_unit
#print axioms primitive_multiplier_spec

end LeanProofs.IPRA.AnalyticNumberTheory.Voronoi
