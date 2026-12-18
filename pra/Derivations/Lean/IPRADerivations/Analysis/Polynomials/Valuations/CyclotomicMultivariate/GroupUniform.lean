import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupFamily

/-!
# Simultaneously bounding the actual group-ring evaluations

Each of K group-ring elements is a list of d matrix coefficients
and exponent vectors of length s. Starting from bounds at I+X
with the coordinates of X of valuation at least r/L, the same
tuple of roots works for every element and every power 1 ≤ j ≤ M.
Its level bound is independent of K, d and the exponent bound N.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open PrimePowerGauss (denom)
open RationalCyclotomicLattice (action subst_action generator generator_action)
open RationalMatrixHorner.Multivariate.Translation (width subst_width)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s s₀ d N K M r L C B R k j : PTm n}

def response (p U m H P X s d M R C : PTm n) :=
  Fm.all (le one (var 0) ⟶ le (var 0) (Syn.shift M) ⟶
    valLE (groupCost (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (Syn.shift P) (Syn.shift s) (Syn.shift d) (Syn.shift R) (var 0))
      (valAdd (sourceCost (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
        (Syn.shift P) (Syn.shift X) (Syn.shift s) (Syn.shift d)) (valFin one (Syn.shift C))))
ipra_subst response [subst_valLE,subst_groupCost,subst_valAdd,subst_sourceCost,subst_valFin,
  Syn.subst_shift,Syn.shift_subst]

def responses (p U m H D s d K M R C : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    response (Syn.shift p) (Syn.shift U) (Syn.shift m) (Syn.shift H)
      (polynomial (Syn.shift D) (var 0)) (original (Syn.shift D) (var 0))
      (Syn.shift s) (Syn.shift d) (Syn.shift M) (Syn.shift R) (Syn.shift C))
ipra_subst responses [subst_response,subst_polynomial,subst_original,Syn.subst_shift,Syn.shift_subst]

theorem responses_at (a : Γ ⊢[PRAAx] responses p U m H D s d K M R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H (polynomial D k) s d R j)
      (valAdd (sourceCost p U m H (polynomial D k) (original D k) s d) (valFin one C)) := by
  ipra_specialize a at k as h with [hk] using [responses,subst_response,subst_polynomial,subst_original]
  ipra_elim h at j with [hj,b] using [response,subst_valLE,subst_groupCost,subst_valAdd,
    subst_sourceCost,subst_valFin]

private theorem from_row (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (v : Γ ⊢[PRAAx] allPowers p U m H (groupRows m D s d N K) s (width d N s) K M R C)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H (polynomial D k) s d R j)
      (valAdd (sourceCost p U m H (polynomial D k) (original D k) s d) (valFin one C)) := by
  have e := groupRows_at m D s d N hk
  have y := allPowers_at v hk hj b
  ipra_rw [e.andE₁,e.andE₂] at y using [subst_estimate]
  exact group_estimate hp u hN (rows_at a hk) y

theorem responses_of_powers (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (v : Γ ⊢[PRAAx] allPowers p U m H (groupRows m D s d N K) s (width d N s) K M R C) :
    Γ ⊢[PRAAx] responses p U m H D s d K M R C := by
  unfold responses response
  ipra_enter [hk,hj,b] with [hp,u,hN,a,v] using [subst_prime,subst_action,subst_rows,
    subst_allPowers,subst_groupRows,subst_width,subst_valLE,subst_groupCost,subst_valAdd,
    subst_sourceCost,subst_valFin,subst_polynomial,subst_original]
  exact from_row hp u hN a v hk hj b

def groupTuple (p U m H D s d N K M L C B : PTm n) :=
  tuple p U m H (groupRows m D s d N K) s (width d N s) N K M L C B
ipra_subst groupTuple [subst_tuple,subst_groupRows,subst_width]

theorem uniform_group (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (sourceSum p U m H D s d K) (valFin B one)) :
    let R := groupTuple p U m H D s d N K M L C B
    Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R ⋏ responses p U m H D s d K M R C := by
  have h := valLE_trans (groupRows_sum hp u hN a).andE₁ cap
  have v := uniform hp u hN hM hC hr hL hs large dim (groupRows_valid hp hN a) h
  exact .andI v.andE₁ (responses_of_powers hp u hN a v.andE₂)

theorem uniform_group_generator (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hr : Γ ⊢[PRAAx] le one r) (hL : Γ ⊢[PRAAx] le one L) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (orderBound p s₀ M L C (M*B)) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p (generator p m H) m H D s d N K r L)
    (cap : Γ ⊢[PRAAx] valLE (sourceSum p (generator p m H) m H D s d K) (valFin B one)) :
    let U := generator p m H
    let R := groupTuple p U m H D s d N K M L C B
    Γ ⊢[PRAAx] uniformRoots p U m H s s₀ M r L C B R ⋏ responses p U m H D s d K M R C :=
  uniform_group hp (generator_action hp dim
    (le_trans (CyclotomicPowers.bound_pos _ _ _ _ hL) large)) hN hM hC hr hL hs large dim a cap

#print axioms responses_at
#print axioms responses_of_powers
#print axioms uniform_group
#print axioms uniform_group_generator

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
