import IPRADerivations.Foundations.BoundedLabelPairs
import IPRADerivations.Foundations.GeneratedModels.ClassCover

/-! # Monotonicity of the number of distinct pairs

Both tables can contain repetitions. A matching row for each pair
suffices, with no given program for finding the matches. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open MaximalContexts (Uses)

variable {D : PRAModel} {x : D.V} {N M z w : PTm 1} {A B F G : PTm 2}

def hasPair (D : PRAModel) (x : D.V) (F G : PTm 2) (M w a b : PTm 1) :=
  ∃ j, lt j M ∈ theory D x ∧ (a ≐ inst2 F j w) ∈ theory D x ∧ (b ≐ inst2 G j w) ∈ theory D x

private def matchesPair (A B F G : PTm 2) : PTm 3 :=
  let same (a f : PTm 2) : PTm 3 := eqb (inst2 a (var 1) (fstT (var 2))) (inst2 f (var 0) (sndT (var 2)))
  monus one (same A F) + monus one (same B G)

private theorem matches_at {n : ℕ} {Γ : List (Fm PTm n)} (A B F G : PTm 2) (j i z w : PTm n) :
    Γ ⊢[PRAAx] inst3 (matchesPair A B F G) j i (pairT z w) ≐
      monus one (eqb (inst2 A i z) (inst2 F j w)) +
      monus one (eqb (inst2 B i z) (inst2 G j w)) := by
  ipra_eval! [matchesPair,subst_inst2,subst_eqb]

private theorem matches_iff {i j : PTm 1} :
    (inst3 (matchesPair A B F G) j i (pairT z w) ≐ zero) ∈ theory D x ↔
      (inst2 A i z ≐ inst2 F j w) ∈ theory D x ∧ (inst2 B i z ≐ inst2 G j w) ∈ theory D x := by
  constructor
  · intro h
    change (inst2 A i z ≐ inst2 F j w ⋏ inst2 B i z ≐ inst2 G j w) ∈ theory D x
    ipra_derive [h]
    have s := (matches_at A B F G j i z w).eqSymm.eqTrans h
    exact .andI (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_left s))
      (Common.eq_of_eqb_compl_zero (Common.add_eq_zero_right s))
  · rintro ⟨a,b⟩
    ipra_derive [a,b]
    exact (matches_at A B F G j i z w).eqTrans ((congrAdd (Common.eqb_compl_zero_of_eq a)
      (Common.eqb_compl_zero_of_eq b)).eqTrans (add_zero zero))

theorem joint_size_le
    (cover : ∀ i, lt i N ∈ theory D x → hasPair D x F G M w (inst2 A i z) (inst2 B i z)) :
    le (size (joint A B) N z) (size (joint F G) M w) ∈ theory D x := by
  refine size_le_of_cover (matchesPair A B F G) (pairT z w)
    (of_derivation Uses.nil (joint_laws A B N z)) (of_derivation Uses.nil (joint_laws F G M w)) ?_ ?_
  · intro i hi
    obtain ⟨j,hj,pair⟩ := cover i hi
    exact ⟨j,hj,matches_iff.mpr pair⟩
  · intro i j u v _ _ _ _ ui vj eq
    obtain ⟨a,b⟩ := matches_iff.mp ui
    obtain ⟨c,d⟩ := matches_iff.mp vj
    ipra_derive [a,b,c,d,eq]
    have same := joint_eq eq
    exact joint_of_eq (a.eqTrans (same.andE₁.eqTrans c.eqSymm))
      (b.eqTrans (same.andE₂.eqTrans d.eqSymm))

#print axioms joint_size_le

end LeanProofs.IPRA.Foundations.BoundedClasses
