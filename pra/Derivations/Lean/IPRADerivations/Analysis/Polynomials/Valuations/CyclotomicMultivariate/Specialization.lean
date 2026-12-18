import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Iteration

/-!
# A simultaneous tuple of cyclotomic roots

For all coordinates, read out the root chosen at the corresponding
step of the reverse traversal. They all have the same bound on
their p-power orders and the same upper bound on the valuation of
the difference from the identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open PrimePowerGauss (denom subst_denom)
open RationalCyclicAction (power subst_power)
open RationalCyclotomicLattice (action subst_action localValue subst_localValue)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s d N K M r L C B t R i : PTm n}

def output (p U m H D s d N K M L C B : PTm n) :=
  table (run p U m H D s d N K M L C B) s
ipra_subst output [subst_table,subst_run]

def rootAt (p U m H R s i : PTm n) := chosen p U m H R (coordinate s i)
ipra_subst rootAt [subst_chosen,subst_coordinate]

def goodRoot (p U m H s M r L C B Z : PTm n) :=
  matEq (power Z m (pw p (orderBound p s M L C B))) (identityMat m) m m ⋏
    valLE (localValue p U m H (matSub Z (identityMat m) m m)) (valFin r (L*M))
ipra_subst goodRoot [subst_matEq,subst_power,subst_orderBound,subst_identityMat,
  subst_valLE,subst_localValue,subst_matSub,subst_valFin]

def roots (p U m H s M r L C B R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    goodRoot (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (Syn.shift s) (Syn.shift M) (Syn.shift r) (Syn.shift L) (Syn.shift C) (Syn.shift B)
      (rootAt (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H) (Syn.shift R)
        (Syn.shift s) (var 0)))
ipra_subst roots [subst_goodRoot,subst_rootAt,Syn.subst_shift,Syn.shift_subst]

theorem roots_at (a : Γ ⊢[PRAAx] roots p U m H s M r L C B R) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] goodRoot p U m H s M r L C B (rootAt p U m H R s i) := by
  ipra_elim a at i with [hi] using [roots,subst_goodRoot,subst_rootAt]

private theorem at_step (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum costs K (state p U m H D s d N K M L C B zero)) (valFin B one))
    (ht : Γ ⊢[PRAAx] lt t s) :
    Γ ⊢[PRAAx] goodRoot p U m H s M r L C B
      (chosen p U m H (output p U m H D s d N K M L C B) t) := by
  have ih := iterate hp u hN hM hC hr hL large a cap (le_of_lt ht)
  have e := choice hp u hN hM hC hr hL large a cap ht ih
  have q := chosen_at p U m H D s d N K M L (precision s C) (succ B) ht
  unfold output run
  ipra_rw [q] using [subst_goodRoot]
  exact .andI e.andE₂.andE₂.andE₁ (CyclotomicPowers.result_radius hp u large dim e)

theorem specialize (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L)
    (large : Γ ⊢[PRAAx] le (orderBound p s M L C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] family p U m H D s d N K M r L)
    (cap : Γ ⊢[PRAAx] valLE (valSum costs K (state p U m H D s d N K M L C B zero)) (valFin B one)) :
    Γ ⊢[PRAAx] roots p U m H s M r L C B (output p U m H D s d N K M L C B) ⋏
      controlled (state p U m H D s d N K M L C B zero)
        (state p U m H D s d N K M L C B s) K (valFin one C) := by
  have e := iterate hp u hN hM hC hr hL large a cap (le_refl _)
  refine .andI ?_ (widen e (allowance_le hC (le_refl _)))
  unfold roots
  ipra_enter [hi] with [hp,u,hN,hM,hC,hr,hL,large,dim,a,cap] using
    [subst_prime,subst_action,subst_orderBound,subst_denom,subst_family,subst_valLE,subst_valSum,
      subst_state,subst_valFin,subst_goodRoot,subst_rootAt,subst_output]
  exact at_step hp u hN hM hC hr hL large dim a cap (coordinate_lt hi)

#print axioms roots_at
#print axioms specialize

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
