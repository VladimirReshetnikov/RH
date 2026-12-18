import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicLine.Preparation
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicTwists.Actions

/-!
# A common tuple of twists from line norm relations

Each row can use its own distinguished polynomial and auxiliary
factors. The root selected on its first axis is used only for
preparation. The final tuple is shared by all rows and all powers
from 1 to M. Both the norm relation and the ambient block can use
the same level, fixed independently of the size of each row.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicMultivariate (polynomial rows subst_rows groupCost subst_groupCost groupNorm subst_groupNorm)
open CyclotomicTwists (targetSum sources subst_sources chosen subst_chosen)
open PrimePowerGauss (denom)
open RationalCyclicAction (difference)
open RationalCyclotomicLattice (action generator generator_action)
open RationalLocalExceptional (natVal subst_natVal)
open RationalMatrixHorner.Multivariate (centralPolynomial subst_centralPolynomial)
open RationalPrimeValuation (nonzero subst_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D T s s₀ d E N G K M C B k R j : PTm n}

def selection (p U m H D T s s₀ d E N K M C B : PTm n) :=
  CyclotomicTwists.selection p U m H (prepared p U m H D T s s₀ N K C B)
    s (arity p s₀ C B) d E K M C B
ipra_subst selection [CyclotomicTwists.subst_selection,subst_prepared,subst_arity]

def result (p U m H D T s s₀ d E N K M C B R : PTm n) :=
  let Z := prepared p U m H D T s s₀ N K C B
  chosen p U m H Z s (arity p s₀ C B) d K M C B R ⋏
    rows p U m H Z s d E K one (slopeDen p s₀ C B) ⋏
    sources p U m H Z s d K T C
ipra_subst result [subst_chosen,subst_prepared,subst_arity,subst_rows,subst_slopeDen,subst_sources]

theorem select (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hN : Γ ⊢[PRAAx] le two N)
    (hE : Γ ⊢[PRAAx] le one E) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) H)
    (order : Γ ⊢[PRAAx] le (auxiliary p s₀ C B) G)
    (a : Γ ⊢[PRAAx] systems p U m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    Γ ⊢[PRAAx] result p U m H D T s s₀ d E N K M C B (selection p U m H D T s s₀ d E N K M C B) := by
  have bound := arity_bound s₀ C B hp.andE₁
  have aux := le_trans (auxiliary_le_final K M B hp.andE₁ hs₀ hC) large
  have b := prepare hp u dim hN hs₀ hC aux order a cap
  exact .andI (CyclotomicTwists.select hp u hE hM hC (le_trans hs₀ bound) (le_trans hs bound)
    large dim b.andE₁ b.andE₂ cap) b

theorem select_generator (hp : Γ ⊢[PRAAx] prime p) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (hN : Γ ⊢[PRAAx] le two N) (hE : Γ ⊢[PRAAx] le one E)
    (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) H)
    (order : Γ ⊢[PRAAx] le (finalLevel p s₀ K M C B) G)
    (a : Γ ⊢[PRAAx] systems p (generator p m H) m H D T s s₀ d E N G K)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    let U := generator p m H
    Γ ⊢[PRAAx] result p U m H D T s s₀ d E N K M C B (selection p U m H D T s s₀ d E N K M C B) := by
  have q := CyclotomicTwists.denominator_pos (le_trans hs₀ (arity_bound s₀ C B hp.andE₁)) hC
  have u := generator_action hp dim (le_trans (CyclotomicPowers.bound_pos _ _ _ _ q) large)
  exact select hp u dim hN hE hM hC hs₀ hs large
    (le_trans (auxiliary_le_final K M B hp.andE₁ hs₀ hC) order) a cap

theorem value_bound (hC : Γ ⊢[PRAAx] le one C)
    (v : Γ ⊢[PRAAx] result p U m H D T s s₀ d E N K M C B R)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H (polynomial D k) s d R j)
      (valAdd (entry T k) (valFin one C)) := by
  have e := prepared_at p U m H D T s s₀ N C B hk
  ipra_rw [← e.andE₁] using [subst_valLE,subst_groupCost]
  exact CyclotomicTwists.value_bound hC v.andE₂.andE₂ v.andE₁ hk hj b

theorem norm_bound (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hC : Γ ⊢[PRAAx] le one C)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (v : Γ ⊢[PRAAx] result p U m H D T s s₀ d E N K M C B R)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let q := groupNorm p U m H (polynomial D k) s d R j
    Γ ⊢[PRAAx] nonzero q ⋏ valLE (valFin (natVal p q) m) (valAdd (entry T k) (valFin one C)) := by
  have e := prepared_at p U m H D T s s₀ N C B hk
  ipra_rw [← e.andE₁] at c using [subst_centralPolynomial]
  dsimp only
  ipra_rw [← e.andE₁] using [subst_nonzero,subst_groupNorm,subst_valLE,subst_valFin,subst_natVal]
  exact CyclotomicTwists.norm_bound hp u dim hC v.andE₂.andE₁ v.andE₂.andE₂ cap v.andE₁ hk hj b c

#print axioms select
#print axioms select_generator
#print axioms value_bound
#print axioms norm_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicLine
