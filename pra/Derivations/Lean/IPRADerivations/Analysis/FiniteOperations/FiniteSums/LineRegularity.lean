import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridDigits
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BoundedIndicatorVariation

/-! # A uniform variation bound on coordinate lines

For each base word and free digit, ask for a bit program agreeing
with the test on all words with the other digits fixed. The program
may depend on the line. It extends through the right endpoint A,
one beyond the largest digit. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open RuntimePermutationWords (digit)

open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {F : PTm 2} {L q d r s i h l a j K : PTm 1}

open RowVariation (boundedIndicator)

def aligned (M : PRAModel) (x : M.V) (A d i u v : PTm 1) : Prop :=
  ∀ k, lt k d ∈ theory M x → (lt k i ∈ theory M x ∨ lt i k ∈ theory M x) →
    (digit A v k ≐ digit A u k) ∈ theory M x

def agrees (M : PRAModel) (x : M.V) (F P : PTm 2) (A d i u : PTm 1) : Prop :=
  ∀ v, lt v (pw A d) ∈ theory M x → aligned M x A d i u v →
    (inst2 F v (var 0) ≐ inst2 P (digit A v i) (var 0)) ∈ theory M x

def regular (M : PRAModel) (x : M.V) (F : PTm 2) (A d K : PTm 1) : Prop :=
  ∀ i, lt i d ∈ theory M x → ∀ u, lt u (pw A d) ∈ theory M x →
    ∃ P, boundedIndicator M x P A K ∧ agrees M x F P A d i u

theorem trace_aligned (r s h : PTm 1)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (hl : lt l (pw L i) ∈ theory M x) (hj : lt j L ∈ theory M x)
    (ia : le i a ∈ theory M x) (ai : le a (succ i) ∈ theory M x) :
    aligned M x (L*q) d i (trace L q d r s i h l i zero) (trace L q d r s i h l a j) := by
  intro k hk side
  rcases side with ki | ik
  · ipra_derive [hL,hq,hk,ki,ia]
    exact (trace_low _ _ _ _ _ hL hq hk ki ia).eqTrans
      (trace_low _ _ _ _ _ hL hq hk ki (le_refl _)).eqSymm
  · ipra_derive [hL,hq,hl,hj,hk,ik,ai]
    exact (trace_high _ _ _ hL hq hl hj hk ik ai).eqTrans
      (trace_high _ _ _ hL hq hl hL hk ik (le_succ_self _)).eqSymm

#print axioms trace_aligned

end LeanProofs.IPRA.Analysis.ResidueGrid
