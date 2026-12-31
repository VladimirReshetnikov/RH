import IPRADerivations.Foundations.GeneratedModels.FirstCoverLabels

/-! # Matching targets have equal codes at every cutoff

The same candidates cover either target. If the prefix contains no such
candidate, both searches return the cutoff, and their codes still agree.
Stabilization is only needed to read the code back as a representative. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FirstZeroTest (first first_iff first_spec)

variable {M : PRAModel} {x : M.V} {R : PTm 3} {y K i j : PTm 1} {active : PTm 1 → Prop}

theorem Matches.of_eq {u v : PTm 1}
    (h : Matches M x R y i j) (a : (u ≐ i) ∈ theory M x) (b : (v ≐ j) ∈ theory M x) :
    Matches M x R y u v := by
  unfold Matches at h ⊢
  ipra_derive [a,b,h]
  ipra_rw [a,b] using [subst_inst3]
  exact h

theorem first_congr (h : ∀ k, Matches M x R y k i ↔ Matches M x R y k j) (b : PTm 1) :
    (first R b i y ≐ first R b j y) ∈ theory M x := by
  have side : ∀ u v, (∀ k, Matches M x R y k v → Matches M x R y k u) →
      le (first R b u y) (first R b v y) ∈ theory M x := by
    intro u v inc
    have cap : le (first R b u y) b ∈ theory M x :=
      of_derivation .nil (first_spec R b u y zero).andE₁
    apply (first_iff cap).mpr
    intro k low hit
    have miss := ipra_fact [low] => (first_spec R b u y k).andE₂.andE₂.impE low
    exact mem_neg_iff.mp miss (inc k hit)
  ipra_derive [a := side i j (fun k => (h k).mpr),c := side j i (fun k => (h k).mp)]
  exact le_antisymm a c

theorem Labels.matches_iff (labels : ∀ n, Labels M x R n y K active)
    (hit : Matches M x R y i j) (k : PTm 1) :
    Matches M x R y k i ↔ Matches M x R y k j := by
  let n := succ (i+j+k)
  have hi : lt i n ∈ theory M x :=
    of_derivation .nil (Order.lt_succ_of_le (le_trans (le_add_right i j) (le_add_right _ _)))
  have hj : lt j n ∈ theory M x :=
    of_derivation .nil (Order.lt_succ_of_le (le_trans (le_add_left j i) (le_add_right _ _)))
  have hk : lt k n ∈ theory M x := of_derivation .nil (Order.lt_succ_of_le (le_add_left _ _))
  have l := labels n
  exact ⟨fun m => l.laws.trans k i j hk hi hj m hit,
    fun m => l.laws.trans k j i hk hj hi m (l.symm hi hj hit)⟩

theorem Labels.code_congr (labels : ∀ n, Labels M x R n y K active)
    (hit : Matches M x R y i j) (b : PTm 1) :
    (code R b y i ≐ code R b y j) ∈ theory M x := by
  ipra_derive [e := first_congr (Labels.matches_iff labels hit) b]
  exact congrAp2 (sumF (BoundedReflection.sgB (keep R))) e (.eqRefl y)

#print axioms Matches.of_eq
#print axioms first_congr
#print axioms Labels.matches_iff
#print axioms Labels.code_congr

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
