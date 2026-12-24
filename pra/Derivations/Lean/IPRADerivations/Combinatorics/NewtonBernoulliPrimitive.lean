import IPRADerivations.Combinatorics.NewtonBernoulliCoefficient

/-! # Reading a Newton coefficient from a discrete primitive

For a fixed degree k, certify a polynomial P(m) = cm + m²r(m)
by checking its first difference (k+1)! m^k. Summation and uniqueness
of the linear coefficient then give β_N(0) = c N^k, even for N = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Algebra.IntegerLinearTerm (expansion subst_expansion)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.IntOrder (zabs)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k a b : ℕ} {r : ZT 1}

def primitive (a b : ℕ) (r : ZT 1) (m : PTm n) :=
  expansion m (ZT.natLit a - ZT.natLit b) (r.subst ![m])

theorem subst_primitive {l : ℕ} (σ : Fin n → PTm l) (a b : ℕ) (r : ZT 1) (m : PTm n) :
    (primitive a b r m).subst σ = primitive a b r (Syn.subst σ m) := by
  simp only [primitive,subst_expansion,ZT.subst_sub,ZT.subst_natLit]
  simp only [ZT.subst,Syn.subst_subst,subst_vecCons,subst_vecEmpty]

def IsPrimitive (k a b : ℕ) (r : ZT 1) : Prop :=
  ∀ {l : ℕ} {Δ : List (Fm PTm l)} (m : PTm l),
    Δ ⊢[PRAAx] ZT.eq (primitive a b r (succ m))
      (primitive a b r m + ZT.ofNat (fact (num (k+1)) * pw m (num k)))

private theorem add_power (N m : PTm n) (h : IsPrimitive k a b r)
    (ih : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (num (k+1)) * powerSum N (num k) zero m))
      (ZT.ofNat (pw N (num k)) * primitive a b r m)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (num (k+1)) * powerSum N (num k) zero (succ m)))
      (ZT.ofNat (pw N (num k)) * primitive a b r (succ m)) := by
  have scale : Γ ⊢[PRAAx] pw (zero + m*N) (num k) ≐ pw m (num k) * pw N (num k) :=
    (congrAp2 powF (.eqRefl _) (zero_add _)).eqTrans (pw_mul_bases _ _ _)
  ipra_lc 𝔞 (fact (num (k+1))) * (natEq (powerSum_succ (Γ := Γ) N (num k) zero m) +
    natEq scale) + ZT.toZ_eq ih - 𝔞 (pw N (num k)) * ZT.toZ_eq (h (Δ := Γ) m)

theorem powerSum_primitive (N m : PTm n) (h : IsPrimitive k a b r) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (num (k+1)) * powerSum N (num k) zero m))
      (ZT.ofNat (pw N (num k)) * primitive a b r m) := by
  ipra_induct m (by trivial) using [subst_powerSum,subst_primitive]
  · ipra_lc [primitive,expansion]
      𝔞 (fact (num (k+1))) * natEq (powerSum_zero (Γ := Γ) N (num k) zero)
  ipra_step [ih] using [subst_powerSum,subst_primitive,InductTactics.ztShift,ZT.subst_ofNat,fact,pw,subst_ap2,PTm.subst_num]
  exact add_power _ _ h ih

theorem beta_of_primitive (N : PTm n) (h : IsPrimitive k a b r) :
    Γ ⊢[PRAAx] ZT.eq (beta N (num k) zero)
      (ZT.ofNat (pw N (num k)) * (ZT.natLit a - ZT.natLit b)) := by
  let d := beta N (num k) zero - ZT.ofNat (pw N (num k)) * (ZT.natLit a - ZT.natLit b)
  let m := succ (zabs d)
  refine Algebra.IntegerLinearTerm.unique (m := m) (le_refl m)
    (r := remainder N (num k) zero m) (s := ZT.ofNat (pw N (num k)) * r.subst ![m]) ?_
  have newton : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (fact (num (k+1)) * powerSum N (num k) zero m))
      (expansion m (beta N (num k) zero) (remainder N (num k) zero m)) :=
    powerSum_expansion N (num k) zero m
  ipra_zlc [primitive,expansion] powerSum_primitive (Γ := Γ) N m h - newton

#print axioms subst_primitive
#print axioms powerSum_primitive
#print axioms beta_of_primitive

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
