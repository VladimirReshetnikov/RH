import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.AllPowers

/-!
# One root order bound for at most s₀ variables

Fix the number s₀ of available coordinates, maximum exponent M,
slope r/L, total initial budget B and error 1/C. The level can be
fixed before seeing the polynomials, their points, the number of
rows, their degrees or the actual number s ≤ s₀ of variables.

All evaluations take place in a single cyclotomic matrix block.
For the canonical block the order and dimension conditions alone
supply the required action.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PrimePowerGauss (denom limit scale)
open RationalCyclicAction (power subst_power period_multiple)
open RationalCyclotomicLattice (action generator generator_action stride stride_eq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s s₀ d N K M r L C B R i Z : PTm n}

theorem orderBound_mono (p M L C B : PTm n) (hs : Γ ⊢[PRAAx] le s s₀) :
    Γ ⊢[PRAAx] le (orderBound p s M L C B) (orderBound p s₀ M L C B) := by
  unfold orderBound CyclotomicPowers.bound limit scale precision
  refine mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two ?_)
  ipra_le 𝔞 (succ B*two*p*pw p M*C*succ two) * sl hs

theorem goodRoot_mono (hs : Γ ⊢[PRAAx] le s s₀)
    (a : Γ ⊢[PRAAx] goodRoot p U m H s M r L C B Z) :
    Γ ⊢[PRAAx] goodRoot p U m H s₀ M r L C B Z := by
  have h := stride_eq p (orderBound_mono p M L C B hs)
  refine .andI ?_ a.andE₂
  ipra_rw [h.eqTrans (mul_comm _ _)] using [subst_matEq,subst_power]
  exact period_multiple _ a.andE₁

def uniformRoots (p U m H s s₀ M r L C B R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    goodRoot (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (Syn.shift s₀) (Syn.shift M) (Syn.shift r) (Syn.shift L) (Syn.shift C)
      (Syn.shift M * Syn.shift B) (rootAt (Syn.shift p) (Syn.shift U) (Syn.shift m)
        (Syn.shift H) (Syn.shift R) (Syn.shift s) (var 0)))
ipra_subst uniformRoots [subst_goodRoot,subst_rootAt,Syn.subst_shift,Syn.shift_subst]

theorem uniformRoots_at (a : Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R)
    (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] goodRoot p U m H s₀ M r L C (M*B) (rootAt p U m H R s i) := by
  ipra_elim a at i with [hi] using [uniformRoots,subst_goodRoot,subst_rootAt]

theorem uniform (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p U m H D s d K) (valFin B one)) :
    let R := tuple p U m H D s d N K M L C B
    Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R ⋏ allPowers p U m H D s d K M R C := by
  have b := le_trans (orderBound_mono p M L C (M*B) hs) large
  have e := move_powers hp u hN hM hC hr hL b dim a cap
  have y := e.andE₁
  refine .andI ?_ e.andE₂
  unfold uniformRoots
  ipra_enter [hi] with [hs,y] using [subst_roots,subst_tuple,subst_goodRoot,subst_rootAt]
  exact goodRoot_mono hs (roots_at y hi)

theorem uniform_generator (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p (generator p m H) m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (initialSum p (generator p m H) m H D s d K) (valFin B one)) :
    let U := generator p m H
    let R := tuple p U m H D s d N K M L C B
    Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R ⋏ allPowers p U m H D s d K M R C :=
  uniform hp (generator_action hp dim (le_trans (CyclotomicPowers.bound_pos _ _ _ _ hL) large))
    hN hM hC hr hL hs large dim a cap

#print axioms orderBound_mono
#print axioms goodRoot_mono
#print axioms uniformRoots_at
#print axioms uniform
#print axioms uniform_generator

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
