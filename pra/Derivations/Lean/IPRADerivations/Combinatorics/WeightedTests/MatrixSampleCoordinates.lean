import IPRADerivations.Combinatorics.WeightedTests.MatrixSampleCosets

/-! # The same list of translations enumerates each coset

Use the sample permutation at an arbitrary origin. Reading the right
difference from that origin recovers the sample rank in both factors. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (range_at inverse_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f x y i j k g : PTm n} {K : PTm 2}

def place (K : PTm 2) : PTm 3 :=
  inst2 (permutation true) (var 1) (pairT (inst2 (locate K) (var 0) (var 2)) (fstT (var 2)))

def slot (K : PTm 2) : PTm 3 :=
  inst2 (decode K) (rightDifference (var 0) (var 1) (fstT (var 2))) (var 2)

theorem place_at (K : PTm 2) (q p d f x y a r : PTm n) :
    let t := data q p d f x y
    Γ ⊢[PRAAx] inst3 (place K) a r t ≐ inst2 (permutation true) r
      (pairT (inst2 (locate K) a t) (args q p d f)) := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![a,r,data q p d f x y] (place K) ≐ _
  simp only [place,subst_inst2,subst_pairT,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst2 _ (.eqRefl _) (Common.congrPairT (.eqRefl _) (fst_pair _ _))

theorem slot_at (K : PTm 2) (q p d f x y i r : PTm n) :
    let t := data q p d f x y
    Γ ⊢[PRAAx] inst3 (slot K) i r t ≐ inst2 (decode K) (rightDifference i r (args q p d f)) t := by
  dsimp only
  change Γ ⊢[PRAAx] Syn.subst ![i,r,data q p d f x y] (slot K) ≐ _
  simp only [slot,subst_inst2,subst_rightDifference,subst_fstT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact congrInst2 _ (congrInst2 _ (.eqRefl _) (Common.congrPairT (.eqRefl _) (fst_pair _ _))) (.eqRefl _)

theorem coset_outward (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y)) (hj : Γ ⊢[PRAAx] lt j (total q p d f))
    (ha : Γ ⊢[PRAAx] lt i (length K q p d f x y)) :
    let t := data q p d f x y
    let b := inst3 (place K) i j t
    Γ ⊢[PRAAx] lt b (total q p d f) ⋏ inst3 (relation K) b j t ≐ zero ⋏ inst3 (slot K) b j t ≐ i := by
  dsimp only
  have a := locate_spec hq hp pos ha
  have b := range_at _ _ _ _ (permutes_ranks hq hp a.andE₁).andE₂.andE₁ hj
  have e := rightDifference_recover hq hp a.andE₁ hj
  ipra_rw [place_at] using [subst_inst3]
  refine .andI b (.andI (relate ?_) ?_)
  · ipra_rw [e] using [subst_both]
    exact a.andE₂.andE₂
  exact (slot_at _ _ _ _ _ _ _ _ _).eqTrans ((congrInst2 _ e (.eqRefl _)).eqTrans a.andE₂.andE₁)

theorem coset_inward (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j (total q p d f)) (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (e : Γ ⊢[PRAAx] inst3 (relation K) i j (data q p d f x y) ≐ zero) :
    let t := data q p d f x y
    let a := inst3 (slot K) i j t
    Γ ⊢[PRAAx] lt a (length K q p d f x y) ⋏ inst3 (place K) a j t ≐ i := by
  dsimp only
  have a := both_decode hq hp (rightDifference_lt hq hp hi hj) (both_of_relation e)
  ipra_rw [slot_at,place_at] using [subst_inst3,subst_inst2]
  exact .andI a.andE₁ ((congrInst2 _ (.eqRefl _) (Common.congrPairT a.andE₂ (.eqRefl _))).eqTrans
    (rightDifference_read hq hp hi hj))

theorem coset_uniform (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (pos : Γ ⊢[PRAAx] le one (size K p d f y))
    (h : Γ ⊢[PRAAx] BoundedClasses.laws (relation K) (total q p d f) (data q p d f x y)) :
    Γ ⊢[PRAAx] BoundedClasses.uniform (relation K) (place K) (slot K) (total q p d f)
      (length K q p d f x y) (data q p d f x y) := by
  refine .andI h ?_
  dsimp only [BoundedClasses.outward,BoundedClasses.inward]
  ipra_enter [hj] with [hq,hp,pos] using [subst_total,subst_length,subst_size,subst_data,subst_inst3]
  refine .andI ?_ ?_
  · ipra_enter [ha] with [hq,hp,pos,hj] using [subst_total,subst_length,subst_size,subst_data,subst_inst3]
    exact coset_outward hq hp pos hj ha
  ipra_enter [hi,e] with [hq,hp,hj] using [subst_total,subst_length,subst_data,subst_inst3]
  exact coset_inward hq hp hj hi e

#print axioms coset_outward
#print axioms coset_inward
#print axioms coset_uniform

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous.Samples
