import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicTwists.Precision
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.GroupNorm
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.TwistGenerators

/-!
# Simultaneous small twists in a cyclotomic block

For matrix group-ring data with a finite family of targets, one
computed tuple of p-power roots works for all powers 1 through M.
The input estimates are at slope 1/(2Cs₀). The final error is
1/C and the level is fixed independently of the exponent bound
and number of summands in the group-ring elements.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CyclotomicMultivariate
open PrimePowerGauss (denom)
open RationalCyclicAction (difference)
open RationalCyclotomicLattice (action generator generator_action)
open RationalLocalExceptional (natVal)
open RationalMatrixHorner.Multivariate (centralPolynomial)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p U m H D s s₀ d N K M C B R T k j : PTm n}

def level (p s₀ K M C B : PTm n) :=
  orderBound p s₀ M (denominator s₀ C) (two*C) (M*(B+K))
ipra_subst level [subst_orderBound,subst_denominator]

def selection (p U m H D s s₀ d N K M C B : PTm n) :=
  groupTuple p U m H D s d N K M (denominator s₀ C) (two*C) (B+K)
ipra_subst selection [subst_groupTuple,subst_denominator]

def chosen (p U m H D s s₀ d K M C B R : PTm n) :=
  uniformRoots p U m H s s₀ M one (denominator s₀ C) (two*C) (B+K) R ⋏
    responses p U m H D s d K M R (two*C)
ipra_subst chosen [subst_uniformRoots,subst_denominator,subst_responses]

theorem select (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K one (denominator s₀ C))
    (x : Γ ⊢[PRAAx] sources p U m H D s d K T C)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B (selection p U m H D s s₀ d N K M C B) :=
  uniform_group hp u hN hM (twice_pos hC) (le_refl _) (denominator_pos hs₀ hC) hs large dim a
    (initial_budget hC x cap)

theorem select_generator (hp : Γ ⊢[PRAAx] prime p)
    (hN : Γ ⊢[PRAAx] le one N) (hM : Γ ⊢[PRAAx] le one M) (hC : Γ ⊢[PRAAx] le one C)
    (hs₀ : Γ ⊢[PRAAx] le one s₀) (hs : Γ ⊢[PRAAx] le s s₀)
    (large : Γ ⊢[PRAAx] le (level p s₀ K M C B) H) (dim : Γ ⊢[PRAAx] m ≐ denom p H)
    (a : Γ ⊢[PRAAx] rows p (generator p m H) m H D s d N K one (denominator s₀ C))
    (x : Γ ⊢[PRAAx] sources p (generator p m H) m H D s d K T C)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one)) :
    let U := generator p m H
    Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B (selection p U m H D s s₀ d N K M C B) :=
  uniform_group_generator hp hN hM (twice_pos hC) (le_refl _) (denominator_pos hs₀ hC) hs large dim a
    (initial_budget hC x cap)

theorem value_bound (hC : Γ ⊢[PRAAx] le one C) (x : Γ ⊢[PRAAx] sources p U m H D s d K T C)
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M) :
    Γ ⊢[PRAAx] valLE (groupCost p U m H (polynomial D k) s d R j)
      (valAdd (entry T k) (valFin one C)) :=
  response_bound hC x z.andE₂ hk hj b

theorem norm_bound (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ denom p H) (hC : Γ ⊢[PRAAx] le one C)
    (a : Γ ⊢[PRAAx] rows p U m H D s d N K one (denominator s₀ C))
    (x : Γ ⊢[PRAAx] sources p U m H D s d K T C)
    (cap : Γ ⊢[PRAAx] valLE (targetSum T K) (valFin B one))
    (z : Γ ⊢[PRAAx] chosen p U m H D s s₀ d K M C B R)
    (hk : Γ ⊢[PRAAx] lt k K) (hj : Γ ⊢[PRAAx] le one j) (b : Γ ⊢[PRAAx] le j M)
    (c : Γ ⊢[PRAAx] centralPolynomial m (polynomial D k) d (difference U m)) :
    let q := groupNorm p U m H (polynomial D k) s d R j
    Γ ⊢[PRAAx] nonzero q ⋏ valLE (valFin (natVal p q) m) (valAdd (entry T k) (valFin one C)) := by
  have f := valIsFin_of_valLE_fin (valLE_trans (source_le p U m H D s d hk)
    (initial_budget hC x cap)) (valFin_isFin _ _)
  have y := responses_at z.andE₂ hk hj b
  have q := group_norm hp u dim (rows_at a hk).andE₂.andE₁ c
    (valIsFin_of_valLE_fin y (valAdd_isFin f (valFin_isFin _ _)))
  exact .andI q.andE₁ (valLE_trans q.andE₂.andE₂ (value_bound hC x z hk hj b))

#print axioms select
#print axioms select_generator
#print axioms value_bound
#print axioms norm_bound

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicTwists
