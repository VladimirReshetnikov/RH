import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEulerFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeList

/-!
# Valuation of an ordered product of paired Euler factors

The j-th entry of E is a pair (k,l) representing the exponent
k−l. At a common precision M greater than v(I−B), every pair of
factors contributes exactly 2 v(I−B), regardless of the exponent.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalLocalEuler

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Polynomials.Valuations
open RationalCyclicAction (difference subst_difference commutes subst_commutes)
open RationalCyclotomicLattice (action subst_action localValue subst_localValue valid_of_action
  difference_lattice difference_valuation)
open RationalLatticeDivisibility (signedPower subst_signedPower signedPower_integral distance subst_distance
  valuedFactors gauge_matProd subst_gauge)
open RationalLiftChainExchange (matProd subst_matProd matProd_zero matProd_succ)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U m H A V B Q R M : PTm n}

private def data (A V Q R m E : PTm n) := pairT (pairT A V) (pairT (pairT Q R) (pairT m E))
ipra_subst data

private def size : PTm 1 := fstT (sndT (sndT (var 0)))

def factor (A V Q R m E i : PTm n) :=
  pair A V m (signedPower Q R m (fstT (entry E i)) (sndT (entry E i)))
ipra_subst factor [subst_pair,subst_signedPower,subst_entry]

private def factors : PTm 2 :=
  let a := fstT (var (n := 2) 1)
  let b := fstT (sndT (var (n := 2) 1))
  let c := sndT (sndT (var (n := 2) 1))
  factor (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (sndT c) (var 0)

private theorem size_at (A V Q R m E : PTm n) :
    Γ ⊢[PRAAx] RationalLiftChainExchange.inst1 size (data A V Q R m E) ≐ m := by
  ipra_eval [RationalLiftChainExchange.inst1,size,data]

private theorem factors_at (A V Q R m E i : PTm n) :
    Γ ⊢[PRAAx] inst2 factors i (data A V Q R m E) ≐ factor A V Q R m E i := by
  ipra_eval [factors,data,subst_factor]

def product (A V Q R m E r : PTm n) := matProd factors size r (data A V Q R m E)
ipra_subst product [subst_matProd,subst_data]

theorem product_zero (A V Q R m E : PTm n) :
    Γ ⊢[PRAAx] product A V Q R m E zero ≐ identityMat m := by
  unfold product
  ipra_rw [matProd_zero,size_at] using [subst_identityMat]

theorem product_succ (A V Q R m E i : PTm n) :
    Γ ⊢[PRAAx] product A V Q R m E (succ i) ≐
      matMul (factor A V Q R m E i) (product A V Q R m E i) m m m := by
  unfold product
  ipra_rw [matProd_succ,size_at,factors_at] using [subst_matMul]

def twice (p U m H B : PTm n) :=
  let t := localValue p U m H (difference B m)
  valAdd t t
ipra_subst twice [subst_valAdd,subst_localValue,subst_difference]

def cost (p U m H B r : PTm n) := valNatMul r (twice p U m H B)
ipra_subst cost [subst_valNatMul,subst_twice]

private theorem measured (E r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H)
    (v : Γ ⊢[PRAAx] unimodular p A V m) (q : Γ ⊢[PRAAx] unimodular p Q R m)
    (c : Γ ⊢[PRAAx] commutes A (difference U m) m) (cq : Γ ⊢[PRAAx] commutes Q (difference U m) m)
    (b : Γ ⊢[PRAAx] integralRect p B m m)
    (lt : Γ ⊢[PRAAx] valLT (localValue p U m H (difference B m)) M)
    (near : Γ ⊢[PRAAx] valLE M (distance p (difference U m) m (pred p*pw p H) A B))
    (small : Γ ⊢[PRAAx] valLE M (localValue p U m H (difference Q m))) :
    Γ ⊢[PRAAx] valuedFactors factors (var 1) p (difference U m) m (pred p*pw p H)
      (data A V Q R m E) (twice p U m H B) r := by
  unfold valuedFactors
  ipra_enter [hi] with [hp,u,dim,v,q,c,cq,b,lt,near,small] using [subst_prime,subst_action,
    subst_unimodular,subst_commutes,subst_difference,subst_integralRect,subst_valLT,subst_localValue,
    subst_valLE,subst_distance,subst_valEq,subst_gauge,subst_inst2,subst_data,subst_twice]
  ipra_rw [factors_at] using [subst_integralRect,subst_commutes,subst_valEq,subst_gauge]
  exact .andI (pair_integral hp v (signedPower_integral _ _ hp q))
    (.andI (central_pair v c (central_signedPower _ _ q cq))
      (pair_value _ _ hp u dim v q c cq b lt near small))

theorem product_value (E r : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H)
    (v : Γ ⊢[PRAAx] unimodular p A V m) (q : Γ ⊢[PRAAx] unimodular p Q R m)
    (c : Γ ⊢[PRAAx] commutes A (difference U m) m) (cq : Γ ⊢[PRAAx] commutes Q (difference U m) m)
    (b : Γ ⊢[PRAAx] integralRect p B m m)
    (lt : Γ ⊢[PRAAx] valLT (localValue p U m H (difference B m)) M)
    (near : Γ ⊢[PRAAx] valLE M (distance p (difference U m) m (pred p*pw p H) A B))
    (small : Γ ⊢[PRAAx] valLE M (localValue p U m H (difference Q m))) :
    let P := product A V Q R m E r
    Γ ⊢[PRAAx] integralRect p P m m ⋏ commutes P (difference U m) m ⋏
      valEq (localValue p U m H P) (cost p U m H B r) := by
  have a := valid_of_action hp u
  have t := gauge_matProd a (difference_lattice hp u) (difference_valuation hp u dim)
    (le_congr (.eqRefl one) dim.eqSymm a.andE₂.andE₁) (size_at _ _ _ _ _ _)
    (measured E r hp u dim v q c cq b lt near small)
  refine .andI t.andE₁ (.andI t.andE₂.andE₁ (valEq_trans t.andE₂.andE₂
    (valSum_const _ _ _ _ ?_)))
  ipra_enter [hi] using [subst_valEq,subst_inst2,subst_twice]
  exact valEq_refl _

#print axioms product_zero
#print axioms product_succ
#print axioms product_value

end LeanProofs.IPRA.Analysis.RationalLocalEuler
