import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDivision
import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifference

/-! # Conjugation of matrix ranks

Applying `i ↦ i⁻¹ g` twice implements `i ↦ g⁻¹ i g`. This supplies
a permutation of the retained ranks and preserves relative positions
up to the same conjugation. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (boundedRange inverseLaw range_at inverse_at subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis.RationalPermutationSum (permutes)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i j g N z : PTm n}

private def twice (a : PTm 2) : PTm 2 := inst2 a (inst2 a (var 0) (var 1)) (var 1)

private theorem twice_at (a : PTm 2) (i z : PTm n) :
    inst2 (twice a) i z = inst2 a (inst2 a i z) z := by
  change Syn.subst ![i,z] (twice a) = _
  simp only [twice,subst_inst2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem twice_range {a : PTm 2} (h : Γ ⊢[PRAAx] boundedRange a N z) :
    Γ ⊢[PRAAx] boundedRange (twice a) N z := by
  unfold boundedRange
  ipra_enter [hi] with [h] using [subst_boundedRange,subst_inst2]
  rw [twice_at]
  exact range_at _ _ _ _ h (range_at _ _ _ _ h hi)

private theorem twice_inverse {a b : PTm 2} (h : Γ ⊢[PRAAx] boundedRange a N z)
    (inv : Γ ⊢[PRAAx] inverseLaw a b N z) :
    Γ ⊢[PRAAx] inverseLaw (twice a) (twice b) N z := by
  unfold inverseLaw
  ipra_enter [hi] with [h,inv] using [subst_boundedRange,subst_inverseLaw,subst_inst2]
  rw [twice_at,twice_at]
  exact (congrInst2 b (inverse_at _ _ _ _ _ inv (range_at _ _ _ _ h hi)) (.eqRefl _)).eqTrans
    (inverse_at _ _ _ _ _ inv hi)

def conjugation := twice relativeIndex
def undoConjugation := twice restoreIndex

theorem permutes_conjugation (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) :
    Γ ⊢[PRAAx] permutes conjugation undoConjugation (total q p d f) (pairT g (args q p d f)) := by
  have perm := permutes_relative hq hp hg
  exact .andI (twice_range perm.andE₁) (.andI (twice_range perm.andE₂.andE₁)
    (.andI (twice_inverse perm.andE₁ perm.andE₂.andE₂.andE₁)
      (twice_inverse perm.andE₂.andE₁ perm.andE₂.andE₂.andE₂)))

theorem conjugation_relative (i g u : PTm n) :
    let inv := fun x y => inst2 (permutation true) y (pairT x u)
    Γ ⊢[PRAAx] inst2 conjugation i (pairT g u) ≐ inv (inv i g) g := by
  rw [conjugation,twice_at]
  exact (relativeIndex_at _ _ _).eqTrans
    (congrInst2 _ (.eqRefl _) (Common.congrPairT (relativeIndex_at _ _ _) (.eqRefl _)))

theorem conjugation_at (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] inst2 conjugation i (pairT g u) ≐
      inst2 (permutation true) (inst2 (permutation false) g (pairT i u)) (pairT g u) := by
  intro u
  have pi := permutes_ranks hq hp hi
  have e := inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₁ hg
  refine (conjugation_relative i g u).eqTrans ((congrInst2 _ e.eqSymm (.eqRefl _)).eqTrans ?_)
  exact permutation_difference true hq hp hi hg (range_at _ _ _ _ pi.andE₁ hg)

theorem conjugation_product (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let u := args q p d f
    let mul := fun x y => inst2 (permutation false) y (pairT x u)
    Γ ⊢[PRAAx] inst2 conjugation (mul g i) (pairT g u) ≐ mul i g := by
  have pg := permutes_ranks hq hp hg
  have bound := range_at _ _ _ _ pg.andE₁ hi
  have back := inverse_at _ _ _ _ _ pg.andE₂.andE₂.andE₁ hi
  refine (conjugation_at hq hp hg bound).eqTrans ((permutation_mixed hq hp hg bound hg).eqTrans ?_)
  exact congrInst2 _ (.eqRefl _) (Common.congrPairT back (.eqRefl _))

theorem conjugation_difference (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
    let u := args q p d f
    let inv := fun x y => inst2 (permutation true) y (pairT x u)
    let c := fun x => inst2 conjugation x (pairT g u)
    Γ ⊢[PRAAx] inv (c i) (c j) ≐ c (inv i j) := by
  intro u inv c
  have pi := permutes_ranks hq hp hi
  have ig := range_at _ _ _ _ pi.andE₁ hg
  have jg := range_at _ _ _ _ (permutes_ranks hq hp hj).andE₁ hg
  have ij := range_at _ _ _ _ pi.andE₂.andE₁ hj
  refine (congrInst2 _ (conjugation_at hq hp hg hj)
    (Common.congrPairT (conjugation_at hq hp hg hi) (.eqRefl u))).eqTrans ?_
  refine (permutation_difference true hq hp hg ig jg).eqTrans ?_
  refine (permutation_compose hq hp hi hg jg).eqTrans ?_
  exact (congrInst2 _ (permutation_mixed hq hp hi hj hg) (.eqRefl _)).eqTrans
    (conjugation_at hq hp hg ij).eqSymm

#print axioms permutes_conjugation
#print axioms conjugation_product
#print axioms conjugation_difference

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
