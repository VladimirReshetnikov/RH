import IPRADerivations.Combinatorics.NewtonBernoulliExpansion
import IPRADerivations.Foundations.SignedParameterSum

/-! # Newton expansion of a power on an arithmetic progression

The partial sums through row j have just one boundary term when
the degree increases by one. Taking j = k+1 kills the boundary and
the final term of the old sum. This works even when i < k. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Combinatorics.NewtonBernoulli

open_ipra
open LeanProofs.IPRA.Foundations

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def pointBody : ZT 5 := S (var 1) (var 2) (var 3) (var 4) (var 0)

def partialSum (N k a i j : PTm n) := SignedParameterSum.sum pointBody N k a i j

ipra_subst partialSum [SignedParameterSum.subst_sum]

theorem partialSum_zero (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N k a i zero) (ZT.ofNat zero) :=
  SignedParameterSum.initial _ _ _ _ _

theorem partialSum_succ (N k a i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N k a i (succ j)) (partialSum N k a i j + S N k a i j) := by
  simpa only [pointBody,partialSum,subst_S,Syn.subst_var,Matrix.cons_val] using
    (SignedParameterSum.step (Γ := Γ) pointBody N k a i j)

private theorem singleton (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N k a i one) (S N k a i zero) := by
  ipra_lc ZT.toZ_eq (partialSum_succ (Γ := Γ) N k a i zero) +
    ZT.toZ_eq (partialSum_zero (Γ := Γ) N k a i)

theorem telescope (N k a i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N (succ k) a i (succ j) -
      ZT.ofNat (a+i*N) * partialSum N k a i (succ j)) (-(flux N k a i j)) := by
  ipra_induct j (by trivial) using [subst_partialSum,subst_flux]
  · ipra_lc ZT.toZ_eq (singleton (Γ := Γ) N (succ k) a i) -
      𝔞 (a+i*N) * ZT.toZ_eq (singleton (Γ := Γ) N k a i) +
      ZT.toZ_eq (S_start (Γ := Γ) N k a i)
  · ipra_step [ih] using [subst_partialSum,subst_flux,InductTactics.ztShift,ZT.subst_ofNat]
    ipra_scope r _ Δ shifting [N,k,a,i]
    ipra_lc [Syn.shift,N',k',a',i',r,Δ]
      ZT.toZ_eq (partialSum_succ (Γ := Δ) N' (succ k') a' i' (succ r)) -
      𝔞 (a'+i'*N') * ZT.toZ_eq (partialSum_succ (Γ := Δ) N' k' a' i' (succ r)) +
      ZT.toZ_eq ih + ZT.toZ_eq (S_step (Γ := Δ) N' k' a' i' r)

theorem raise_degree (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N (succ k) a i (succ (succ k)))
      (ZT.ofNat (a+i*N) * partialSum N k a i (succ k)) := by
  have high : Γ ⊢[PRAAx] lt k (succ k) := le_refl _
  ipra_lc ZT.toZ_eq (telescope (Γ := Γ) N k a i (succ k)) -
    ZT.toZ_eq (flux_cancel N a i high) +
    𝔞 (a+i*N) * (ZT.toZ_eq (partialSum_succ (Γ := Γ) N k a i (succ k)) +
      ZT.toZ_eq (S_cancel N a i high))

theorem point (N k a i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (partialSum N k a i (succ k)) (ZT.ofNat (pw (a+i*N) k)) := by
  ipra_induct k (by trivial) using [subst_partialSum,pw,subst_ap2]
  · ipra_lc ZT.toZ_eq (singleton (Γ := Γ) N zero a i) +
      ZT.toZ_eq (S_zero (Γ := Γ) N zero a i) + natEq (pw_zero (Γ := Γ) a) -
      natEq (pw_zero (Γ := Γ) (a+i*N))
  · ipra_step [ih] using [subst_partialSum,pw,subst_ap2]
    ipra_scope r _ Δ shifting [N,a,i]
    ipra_lc [Syn.shift,N',a',i',r,Δ] ZT.toZ_eq (raise_degree (Γ := Δ) N' r a' i') +
      𝔞 (a'+i'*N') * ZT.toZ_eq ih - natEq (pw_succ (Γ := Δ) (a'+i'*N') r)

#print axioms partialSum_zero
#print axioms partialSum_succ
#print axioms telescope
#print axioms raise_degree
#print axioms point

end LeanProofs.IPRA.Combinatorics.NewtonBernoulli
