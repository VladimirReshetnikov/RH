import IPRADerivations.Combinatorics.WeightedTests.MatrixRankDifferenceChain
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSamples
import IPRADerivations.Combinatorics.UniformClassSelection

/-! # Coset test for a pair of matrix tuple samples

At entries i,j test both factors of the right difference j i⁻¹.
The two coordinates in a coset are the sample taking j to i
and the origin j. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i j k g : PTm n} {K : PTm 2}

def both (K : PTm 2) (q p d f x y g : PTm n) :=
  neg (inst2 K (leftRank q p d f g) x ≐ zero) ⋏ neg (inst2 K (rightRank q p d f g) y ≐ zero)

ipra_subst both [subst_inst2,subst_leftRank,subst_rightRank]

theorem both_decode (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hg : Γ ⊢[PRAAx] lt g (total q p d f)) (e : Γ ⊢[PRAAx] both K q p d f x y g) :
    let t := data q p d f x y
    let a := inst2 (decode K) g t
    Γ ⊢[PRAAx] lt a (length K q p d f x y) ⋏ inst2 (locate K) a t ≐ g := by
  dsimp only
  ipra_rw [decode_at] using [subst_inst2]
  have h := covers (leftRank_lt hq hg) (rightRank_lt hp hg) e.andE₁ e.andE₂
  exact .andI h.andE₁ (h.andE₂.eqTrans (pair_ranks hq hp hg))

def reject (K : PTm 2) (q p d f x y i j : PTm n) :=
  let g := rightDifference i j (args q p d f)
  eqb (inst2 K (leftRank q p d f g) x) zero + eqb (inst2 K (rightRank q p d f g) y) zero

ipra_subst reject [subst_eqb,subst_inst2,subst_leftRank,subst_rightRank,subst_rightDifference,subst_args]

def relation (K : PTm 2) : PTm 3 :=
  let t := var 2
  let u := fstT t
  let q := fstT (fstT u)
  let p := sndT (fstT u)
  let d := fstT (sndT u)
  let f := sndT (sndT u)
  reject K q p d f (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)

theorem relation_at (K : PTm 2) (q p d f x y i j : PTm n) :
    let g := rightDifference i j (args q p d f)
    Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐
      eqb (inst2 K (leftRank q p d f g) x) zero + eqb (inst2 K (rightRank q p d f g) y) zero := by
  change Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐ reject K q p d f x y i j
  ipra_eval [relation,data,args,subst_reject]

theorem relate (e : Γ ⊢[PRAAx] both K q p d f x y (rightDifference i j (args q p d f))) :
    Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐ zero :=
  (relation_at _ _ _ _ _ _ _ _ _).eqTrans
    ((congrAdd (eqb_of_ne e.andE₁) (eqb_of_ne e.andE₂)).eqTrans (zero_add _))

private theorem bits {a b : PTm n} (h : Γ ⊢[PRAAx] eqb a zero + eqb b zero ≐ zero) :
    Γ ⊢[PRAAx] neg (a ≐ zero) ⋏ neg (b ≐ zero) := by
  have l := le_congr (.eqRefl _) h (le_add_right _ _)
  have r := le_congr (.eqRefl _) h (le_add_left _ _)
  exact .andI (.impI (BoundedReflection.one_ne_zero _
      ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans (le_antisymm l (zero_le _)).wk)))
    (.impI (BoundedReflection.one_ne_zero _
      ((eqb_of_eq Prf.hyp0).eqSymm.eqTrans (le_antisymm r (zero_le _)).wk)))

theorem both_of_relation (e : Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐ zero) :
    Γ ⊢[PRAAx] both K q p d f x y (rightDifference i j (args q p d f)) :=
  bits ((relation_at _ _ _ _ _ _ _ _ _).eqSymm.eqTrans e)

theorem common_difference (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (hk : Γ ⊢[PRAAx] lt k (total q p d f)) :
    let u := args q p d f
    Γ ⊢[PRAAx] rightDifference i j u ≐ inst2 (permutation true) (rightDifference i k u)
      (pairT (rightDifference j k u) u) := by
  intro u
  have b := rightDifference_lt hq hp hj hk
  have c := rightDifference_lt hq hp hi hj
  exact (inverse_at _ _ _ _ _ (permutes_ranks hq hp b).andE₂.andE₂.andE₁ c).eqSymm.eqTrans
    (congrInst2 _ (rightDifference_chain hq hp hi hj hk) (.eqRefl _))

#print axioms both_decode
#print axioms both_of_relation
#print axioms common_difference

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples
