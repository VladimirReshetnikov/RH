import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSampledAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInterleaveAction
import IPRADerivations.Foundations.SequenceEntries
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalRetraction

/-! # Relabel a finite action by an equivariant selector

A selector s can repeat some labels and skip others. For a chosen
label s(i), reuse its left translation on all indices. If s commutes
with every such translation, these permutations give the product law
for the matrices U(s(i)) without enumerating the image of s. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 16500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries entry_congr)
open GaussianRationalPermutationSum (boundedRange inverseLaw subst_boundedRange subst_inverseLaw
  range_at inverse_at)
open RationalInvariantSubspace (action_mul)
open RationalMatrixAlgebra
open RationalPermutationSum (permutes of_embeddings)
open RationalPermutationMatrix (matrix subst_matrix selectRows select_row)
open Regular (pointAction pointAction_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U p q s : PTm 2} {N m y w z i j : PTm n}

def reroute (p s : PTm 2) : PTm 2 :=
  let x := sndT (var 1)
  inst2 p (var 0) (pairT (inst2 s (fstT (var 1)) (sndT x)) (fstT x))

theorem reroute_at (p s : PTm 2) (w z i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (reroute p s) j (pairT i (pairT w z)) ≐
      inst2 p j (pairT (inst2 s i z) w) := by
  ipra_eval! [reroute,subst_inst2,subst_pairT]

def routesAt (p s : PTm 2) (N w z i : PTm n) :=
  let x := pairT (inst2 s (Syn.shift i) (Syn.shift z)) (Syn.shift w)
  lt (inst2 s i z) N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 s (inst2 p (var 0) x) (Syn.shift z) ≐
      inst2 p (inst2 s (var 0) (Syn.shift z)) x)

def routes (p s : PTm 2) (N w z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    routesAt p s (Syn.shift N) (Syn.shift w) (Syn.shift z) (var 0))

ipra_subst routesAt [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_pairT]
ipra_subst routes [Syn.shift_subst,Syn.subst_shift,subst_routesAt]

theorem routes_at (h : Γ ⊢[PRAAx] routes p s N w z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] routesAt p s N w z i := by
  ipra_elim h at i with [hi] using [routes,subst_routesAt]

theorem routes_mul (h : Γ ⊢[PRAAx] routes p s N w z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 s (inst2 p j (pairT (inst2 s i z) w)) z ≐
      inst2 p (inst2 s j z) (pairT (inst2 s i z) w) := by
  have row := routes_at h hi
  ipra_elim row.andE₂ at j with [hj] using [subst_inst2,subst_pairT]

private theorem reroute_embeds
    (b : Γ ⊢[PRAAx] boundedRange p N (pairT (inst2 s i z) w))
    (h : Γ ⊢[PRAAx] inverseLaw p q N (pairT (inst2 s i z) w)) :
    Γ ⊢[PRAAx] embeds (reroute p s) (reroute q s) N N (pairT i (pairT w z)) := by
  unfold embeds
  ipra_enter [hj] with [b,h] using [subst_boundedRange,subst_inverseLaw,subst_inst2,subst_pairT]
  ipra_rw* [reroute_at] using [subst_inst2]
  exact .andI (range_at _ _ _ _ b hj) (inverse_at _ _ _ _ _ h hj)

theorem reroute_permutes (h : Γ ⊢[PRAAx] permutes p q N (pairT (inst2 s i z) w)) :
    Γ ⊢[PRAAx] permutes (reroute p s) (reroute q s) N (pairT i (pairT w z)) :=
  of_embeddings (reroute_embeds h.andE₁ h.andE₂.andE₂.andE₁)
    (reroute_embeds h.andE₂.andE₁ h.andE₂.andE₂.andE₂)

theorem routes_hom (act : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (h : Γ ⊢[PRAAx] routes p s N w z) :
    Γ ⊢[PRAAx] finiteHom s p (reroute p s) (reroute q s) N N z w (pairT w z) := by
  refine .andI ?_ ?_
  · unfold inInterval
    ipra_enter [hi] with [h] using [subst_routes,subst_inst2]
    exact (routes_at h hi).andE₁
  ipra_enter [hi] with [act,h] using [subst_leftAction,subst_routes,subst_homRow,subst_pairT]
  refine .andI (reroute_permutes (action_at act (routes_at h hi).andE₁).andE₁) ?_
  ipra_enter [hj] with [h,hi] using [subst_routes,subst_inst2,subst_pairT]
  ipra_rw [reroute_at] using [subst_inst2]
  exact routes_mul h hi hj

theorem pointAction_reroute_at (P s : PTm 2) (m x z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointAction (reroute P s)) i (pairT m (pairT x z)) ≐
      inst2 (pointAction P) (inst2 s i z) (pairT m x) := by
  refine (pointAction_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (pointAction_at _ _ _ _).eqSymm)
  refine packed_vectors_eq_of_entries m _ _ ?_ ?_ ?_
  · unfold matrix selectRows
    exact ⟨_, _, rfl⟩
  · unfold matrix selectRows
    exact ⟨_, _, rfl⟩
  ipra_enter [hj] using [subst_matrix,subst_pairT,subst_inst2]
  exact ipra_chain [select_row (reroute P s) _ _ hj,entry_congr (.eqRefl _) (reroute_at P s _ _ _ _),
    ← select_row P _ _ hj]

theorem pointAction_reroute {P : PTm 2} {x : PTm n}
    (act : Γ ⊢[PRAAx] leftAction (pointAction P) p q N m (pairT m x) w)
    (h : Γ ⊢[PRAAx] routes p s N w z) :
    Γ ⊢[PRAAx] leftAction (pointAction (reroute P s)) (reroute p s) (reroute q s) N m
      (pairT m (pairT x z)) (pairT w z) := by
  have hom := routes_hom act h
  unfold leftAction
  ipra_enter [hi] with [act,hom] using [subst_leftAt,subst_leftAction,subst_finiteHom,subst_pairT]
  refine .andI (hom_row hom hi).andE₁ ?_
  ipra_enter [hj] with [hi,act,hom] using [subst_matEq,subst_inst2,subst_matMul,subst_pairT,
    subst_leftAction,subst_finiteHom]
  ipra_rw* [pointAction_reroute_at P s,hom_mul hom hi hj] using [subst_matEq,subst_matMul,subst_inst2]
  exact action_mul act (interval_at hom.andE₁ hi) (interval_at hom.andE₁ hj)

#print axioms reroute_at
#print axioms routes_at
#print axioms routes_mul
#print axioms reroute_permutes
#print axioms routes_hom
#print axioms pointAction_reroute_at
#print axioms pointAction_reroute

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
