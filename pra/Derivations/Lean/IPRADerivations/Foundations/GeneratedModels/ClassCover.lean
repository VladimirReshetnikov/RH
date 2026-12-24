import IPRADerivations.Foundations.GeneratedModels.ClassSize

/-! # Comparing two finite quotients by a relation

For each row on the left we only need a matching row on the right.
Bounded search chooses a match. If equivalent matches imply equivalent
inputs, the class number of a match separates the input classes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H R : PTm 3} {i j P y : PTm n}

theorem least_match (hj : Γ ⊢[PRAAx] lt j P) (h : Γ ⊢[PRAAx] inst3 R j i y ≐ zero) :
    Γ ⊢[PRAAx] lt (least R P y i) P ⋏ inst3 R (least R P y i) i y ≐ zero := by
  have s := Search.search_found ((trial_at R j i y).eqTrans h) hj
  exact .andI s.andE₁ ((trial_at R _ _ _).eqSymm.eqTrans s.andE₂.andE₁)

private def matchIndex (H R : PTm 3) : PTm 2 :=
  let P := fstT (var 1)
  let z := fstT (sndT (var 1))
  let y := sndT (sndT (var 1))
  index H P z (least R P y (var 0))

private theorem match_at (H R : PTm 3) (P z y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (matchIndex H R) i (pairT P (pairT z y)) ≐
      index H P z (least R P y i) := by
  ipra_eval! [matchIndex,subst_index,subst_least]

variable {D : PRAModel} {x : D.V} {E : PTm 3} {M N z w : PTm 1}

theorem size_le_of_cover (R : PTm 3) (t : PTm 1)
    (a : laws E N z ∈ theory D x) (b : laws H M w ∈ theory D x)
    (find : ∀ i, lt i N ∈ theory D x →
      ∃ j, lt j M ∈ theory D x ∧ (inst3 R j i t ≐ zero) ∈ theory D x)
    (same : ∀ i j u v, lt i N ∈ theory D x → lt j N ∈ theory D x →
      lt u M ∈ theory D x → lt v M ∈ theory D x →
      (inst3 R u i t ≐ zero) ∈ theory D x → (inst3 R v j t ≐ zero) ∈ theory D x →
      (inst3 H u v w ≐ zero) ∈ theory D x → (inst3 E i j z ≐ zero) ∈ theory D x) :
    le (size E N z) (size H M w) ∈ theory D x := by
  have hit (i : PTm 1) (hi : lt i N ∈ theory D x) :
      (lt (least R M t i) M ⋏ inst3 R (least R M t i) i t ≐ zero) ∈ theory D x := by
    obtain ⟨j,hj,match_j⟩ := find i hi
    exact ipra_fact [hj,match_j] => least_match hj match_j
  refine size_le_of_labels (matchIndex H R) (pairT M (pairT w t)) a ?_ ?_
  · intro i hi
    ipra_derive [b,r := hit i hi]
    exact lt_congr (match_at H R M w t i).eqSymm (.eqRefl _) (index_spec b r.andE₁).andE₂
  · intro i j hi hj eq
    have u := hit i hi
    have v := hit j hj
    refine same i j (least R M t i) (least R M t j) hi hj u.1 v.1 u.2 v.2 ?_
    ipra_derive [b,u,v,eq]
    exact related_of_index b u.andE₁ v.andE₁
      ((match_at H R M w t i).eqSymm.eqTrans (eq.eqTrans (match_at H R M w t j)))

#print axioms least_match
#print axioms size_le_of_cover

end LeanProofs.IPRA.Foundations.BoundedClasses
