import IPRADerivations.Combinatorics.WeightedTests.MatrixSampleCoordinates

/-! # Differences on a coset are independent of its origin

The sample label a acts by the inverse of its rank on the left.
Consequently the right difference of the two points labelled a,b
does not depend on the common point from which they are enumerated. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y a b i : PTm n} {K : PTm 2}

def origin (A : PTm 3) : PTm 2 := inst3 A (var 0) zero (var 1)

theorem origin_at (A : PTm 3) (a t : PTm n) :
    Γ ⊢[PRAAx] inst2 (origin A) a t ≐ inst3 A a zero t := by
  ipra_eval [origin,subst_inst3]

theorem origin_embedding (x : PTm n) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) :
    Γ ⊢[PRAAx] embeds (origin (place K)) (origin (slot K)) (length K q p d f x y)
      (total q p d f) (data q p d f x y) := by
  unfold embeds
  ipra_enter [ha] with [hq,hp,pos] using [subst_length,subst_total,subst_size,subst_data,subst_inst2]
  have h := coset_outward hq hp pos (total_pos _ _ hq hp) ha
  ipra_rw [origin_at,origin_at] using [subst_inst2,subst_inst3]
  exact .andI h.andE₁ h.andE₂.andE₂

theorem place_difference (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (length K q p d f x y)) :
    let z := data q p d f x y
    Γ ⊢[PRAAx] rightDifference (inst3 (place K) a i z) i (args q p d f) ≐ inst2 (locate K) a z := by
  dsimp only
  ipra_rw [place_at] using [subst_rightDifference]
  exact rightDifference_recover hq hp (locate_spec hq hp pos ha).andE₁ hi

theorem same_difference (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (ha : Γ ⊢[PRAAx] lt a (length K q p d f x y)) (hb : Γ ⊢[PRAAx] lt b (length K q p d f x y)) :
    let z := data q p d f x y
    let r := fun t => rightDifference (inst3 (place K) a t z) (inst3 (place K) b t z) (args q p d f)
    Γ ⊢[PRAAx] r i ≐ r zero := by
  intro z r
  have read {j : PTm n} (hj : Γ ⊢[PRAAx] lt j (total q p d f)) :
      Γ ⊢[PRAAx] r j ≐ inst2 (permutation true) (inst2 (locate K) a z)
        (pairT (inst2 (locate K) b z) (args q p d f)) :=
    (common_difference hq hp (coset_outward hq hp pos hj ha).andE₁
      (coset_outward hq hp pos hj hb).andE₁ hj).eqTrans
        (congrInst2 _ (place_difference hq hp pos hj ha)
          (Common.congrPairT (place_difference hq hp pos hj hb) (.eqRefl _)))
  exact (read hi).eqTrans (read (total_pos _ _ hq hp)).eqSymm

#print axioms origin_embedding
#print axioms same_difference

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples
