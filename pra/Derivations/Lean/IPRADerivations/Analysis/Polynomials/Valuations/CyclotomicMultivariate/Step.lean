import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Program

/-!
# One simultaneous step of the multivariate procedure

The next recorded root is computed from the current slices. The
new valuation of every polynomial and the total valuation both
increase by at most 1/C.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open CyclotomicAverage (targets_of_old)
open CyclotomicPowers (bound pick result evaluate subst_evaluate each each_at subst_each
  newSum evaluations_at specialize)
open RationalCyclotomicLattice (action subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N R S t K M r L C B k Z : PTm n}

theorem step_result (R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le two C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (bound p M L C B) H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L) (ht : Γ ⊢[PRAAx] lt t s)
    (cap : Γ ⊢[PRAAx] valLE (total p U m H D s d N K R t) (valFin B one)) :
    Γ ⊢[PRAAx] result slices costs exponents p U m H N (args p U m H D s d N R t) K M r L C B :=
  specialize hp u hN hM hC hr hL large (targets_of_old hp u hN hL (old_family R hp u hN a ht))
    (family_powers _ _ a) cap

theorem new_at (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (ht : Γ ⊢[PRAAx] lt t s) (e : Γ ⊢[PRAAx] extendsThrough R S t)
    (hk : Γ ⊢[PRAAx] lt k K) :
    let x := args p U m H D s d N R t
    Γ ⊢[PRAAx] valEq (inst2 costs k (args p U m H D s d N S (succ t)))
      (evaluate p U m H N (inst2 slices k x) (chosen p U m H S t) (inst2 exponents k x)) := by
  dsimp only
  ipra_rw [costs_at,slices_at,exponents_at] using [subst_valEq,subst_evaluate]
  exact new_slice _ hp u hN (family_at a hk).andE₁ ht e

theorem new_sum (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (ht : Γ ⊢[PRAAx] lt t s) (e : Γ ⊢[PRAAx] extendsThrough R S t) :
    Γ ⊢[PRAAx] valEq (total p U m H D s d N K S (succ t))
      (newSum slices exponents p U m H N (args p U m H D s d N R t) K (chosen p U m H S t)) := by
  refine valSum_congr _ _ _ _ _ ?_
  ipra_enter [hk] with [hp,u,hN,a,ht,e] using [subst_prime,subst_action,subst_family,
    subst_extendsThrough,subst_valEq,subst_inst2,subst_args,subst_chosen,CyclotomicAverage.subst_args]
  ipra_scope k sh Δ
  have v := new_at hp u hN a ht e hk
  have w := evaluations_at (Γ := Δ) slices exponents (sh p) (sh U) (sh m) (sh H) (sh N)
    (args (sh p) (sh U) (sh m) (sh H) (sh D) (sh s) (sh d) (sh N) (sh R) (sh t))
    (chosen (sh p) (sh U) (sh m) (sh H) (sh S) (sh t)) k
  exact valEq_trans v (valEq_of_eq w.eqSymm)

def controlled (x y K C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ valLE (inst2 costs (var 0) (Syn.shift y))
    (valAdd (inst2 costs (var 0) (Syn.shift x)) (Syn.shift C))) ⋏
    valLE (valSum costs K y) (valAdd (valSum costs K x) C)
ipra_subst controlled [subst_valLE,subst_valAdd,subst_inst2,subst_valSum,Syn.subst_shift,Syn.shift_subst]

theorem controlled_at {x y : PTm n} (a : Γ ⊢[PRAAx] controlled x y K C) (hk : Γ ⊢[PRAAx] lt k K) :
    Γ ⊢[PRAAx] valLE (inst2 costs k y) (valAdd (inst2 costs k x) C) := by
  ipra_elim a.andE₁ at k with [hk] using [subst_valLE,subst_valAdd,subst_inst2]

theorem advance (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (ht : Γ ⊢[PRAAx] lt t s) (e : Γ ⊢[PRAAx] extendsThrough R S t)
    (q : Γ ⊢[PRAAx] chosen p U m H S t ≐
      pick slices costs exponents p U m H N (args p U m H D s d N R t) K M L C B)
    (v : Γ ⊢[PRAAx] result slices costs exponents p U m H N (args p U m H D s d N R t) K M r L C B) :
    Γ ⊢[PRAAx] controlled (args p U m H D s d N R t) (args p U m H D s d N S (succ t)) K
      (valFin one C) := by
  have w := v.andE₂.andE₂.andE₂.andE₂
  have f := w.andE₁
  have g := w.andE₂
  ipra_rw [← q] at f using [subst_each]
  ipra_rw [← q] at g using [subst_valLE,CyclotomicPowers.subst_newSum]
  refine .andI ?_ (valLE_trans (new_sum hp u hN a ht e).andE₁ g)
  ipra_enter [hk] with [hp,u,hN,a,ht,e,f] using [subst_prime,subst_action,subst_family,
    subst_extendsThrough,subst_valLE,subst_valAdd,subst_inst2,subst_args,subst_chosen,
    subst_each,subst_valFin]
  exact valLE_trans (new_at hp u hN a ht e hk).andE₁ (each_at f hk)

#print axioms step_result
#print axioms new_at
#print axioms new_sum
#print axioms controlled_at
#print axioms advance

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
