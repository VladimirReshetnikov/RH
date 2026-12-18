import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Budget

/-!
# Simultaneous control over the entire substitution history

At each step use the same order bound with a reserve of one unit
in the initial sum. Bounded induction proves that every polynomial's
valuation, and their sum, increase by at most t/((s+2)C) after t
steps. In particular the reserve suffices at every choice of root.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open CyclotomicPowers (result)
open RationalCyclotomicLattice (action subst_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K M r L C B t : PTm n}

def orderBound (p s M L C B : PTm n) := CyclotomicPowers.bound p M L (precision s C) (succ B)
ipra_subst orderBound [CyclotomicPowers.subst_bound,subst_precision]

def run (p U m H D s d N K M L C B : PTm n) :=
  program p U m H D s d N K M L (precision s C) (succ B)
ipra_subst run [subst_program,subst_precision]

def state (p U m H D s d N K M L C B t : PTm n) :=
  args p U m H D s d N (table (run p U m H D s d N K M L C B) t) t
ipra_subst state [subst_args,subst_table,subst_run]

def stable (p U m H D s d N K M L C B t : PTm n) :=
  controlled (state p U m H D s d N K M L C B zero)
    (state p U m H D s d N K M L C B t) K (allowance s C t)
ipra_subst stable [subst_controlled,subst_state,subst_allowance]

theorem choice (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum costs K (state p U m H D s d N K M L C B zero)) (valFin B one))
    (ht : Γ ⊢[PRAAx] lt t s) (ih : Γ ⊢[PRAAx] stable p U m H D s d N K M L C B t) :
    Γ ⊢[PRAAx] result slices costs exponents p U m H N (state p U m H D s d N K M L C B t)
      K M r L (precision s C) (succ B) := by
  have b := keep_cap hC (le_of_lt ht) cap ih
  exact step_result (table (run p U m H D s d N K M L C B) t) hp u hN hM (precision_ge s hC)
    hr hL large a ht b

private theorem next (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (ht : Γ ⊢[PRAAx] lt t s) (ih : Γ ⊢[PRAAx] stable p U m H D s d N K M L C B t)
    (e : Γ ⊢[PRAAx] result slices costs exponents p U m H N (state p U m H D s d N K M L C B t)
      K M r L (precision s C) (succ B)) :
    Γ ⊢[PRAAx] stable p U m H D s d N K M L C B (succ t) := by
  let v := run p U m H D s d N K M L C B
  have b : Γ ⊢[PRAAx] lt t (succ t) := le_refl _
  have q := chosen_at p U m H D s d N K M L (precision s C) (succ B) b
  have h := advance hp u hN a ht (table_extends v (le_of_lt b)) q e
  exact chain ih h (valNatMul_succ t (valFin one (precision s C))).andE₂

theorem iterate (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum costs K (state p U m H D s d N K M L C B zero)) (valFin B one))
    (ht : Γ ⊢[PRAAx] le t s) :
    Γ ⊢[PRAAx] stable p U m H D s d N K M L C B t := by
  ipra_binduct_upto t using [subst_stable]
  · exact start _ _ _
  · ipra_step [ih,hi] with [hp,u,hN,hM,hC,hr,hL,large,a,cap,ht] using
      [subst_stable,subst_prime,subst_action,subst_orderBound,subst_family,subst_valLE,subst_valSum,
        subst_state,subst_valFin]
    have h := lt_of_lt_of_le hi ht
    exact next hp u hN a h ih (choice hp u hN hM hC hr hL large a cap h ih)

#print axioms choice
#print axioms iterate

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
