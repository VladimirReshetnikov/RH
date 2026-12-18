import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleSums

/-! # Sums over a recoded factor

Allow the one-factor list to have its own indexing. The rank on
the unused factor still singles out the identity slice. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalPermutationSum (permutes reindexes sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool} {q p d f x y w i : PTm n} {F H R S : PTm 2}

def coordinate (side : Bool) (R : PTm 2) (q p d f w i : PTm n) :=
  inst2 R (factorRank side q p d f i) w

ipra_subst coordinate [subst_inst2,subst_factorRank]

def sliceAt (side : Bool) (F H R : PTm 2) (q p d f x y w i : PTm n) :=
  let hit := factorRank (!side) q p d f i ≐ zero
  (hit ⟶ rationalEq (inst2 H (coordinate side R q p d f w i) y) (inst2 F i x)) ⋏
  (neg hit ⟶ (inst2 F i x ≐ scalarZero))

def slice (side : Bool) (F H R : PTm 2) (q p d f x y w : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    sliceAt side F H R (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift x) (Syn.shift y) (Syn.shift w) (var 0))

def copies (side : Bool) (F H R : PTm 2) (q p d f x y w : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    rationalEq (inst2 H (coordinate side R (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift w) (var 0)) (Syn.shift y)) (inst2 F (var 0) (Syn.shift x)))

ipra_subst sliceAt [subst_factorRank,subst_rationalEq,subst_inst2,subst_coordinate,subst_scalarZero]
ipra_subst slice [subst_sliceAt,Syn.shift_subst,Syn.subst_shift]
ipra_subst copies [subst_inst2,subst_rationalEq,subst_coordinate,Syn.shift_subst,Syn.subst_shift]

theorem slice_at (h : Γ ⊢[PRAAx] slice side F H R q p d f x y w)
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    Γ ⊢[PRAAx] sliceAt side F H R q p d f x y w i := by
  ipra_elim h at i with [hi] using [slice,subst_sliceAt,subst_total]

private def pull (R H : PTm 2) : PTm 2 :=
  inst2 H (inst2 R (var 0) (fstT (var 1))) (sndT (var 1))

private theorem pull_at (R H : PTm 2) (i w y : PTm n) :
    Γ ⊢[PRAAx] inst2 (pull R H) i (pairT w y) ≐ inst2 H (inst2 R i w) y := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT w y] (pull R H) ≐ _
  simp only [pull,subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrInst2 H (congrInst2 R (.eqRefl _) (fst_pair _ _)) (snd_pair _ _)

private theorem pull_sum {N : PTm n} (H : PTm 2) (y : PTm n) (perm : Γ ⊢[PRAAx] permutes R S N w) :
    Γ ⊢[PRAAx] sum (pull R H) N (pairT w y) ≐ sum H N y := by
  refine Prf.eqSymm (sum_eq perm ?_)
  unfold reindexes
  ipra_enter [_hi] using [subst_inst2]
  exact (pull_at _ _ _ _ _).eqSymm

theorem sum_slice (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes R S (factorSize side q p d f) w)
    (read : Γ ⊢[PRAAx] slice side F H R q p d f x y w) :
    Γ ⊢[PRAAx] sum F (total q p d f) x ≐ sum H (factorSize side q p d f) y := by
  refine (sum_concentrated hq hp ?_).eqTrans (pull_sum _ _ perm)
  unfold concentrated
  ipra_enter [hi] with [read] using [subst_slice,subst_factorRank,subst_inst2,subst_rationalEq,subst_scalarZero]
  have h := slice_at read hi
  exact .andI (.impI (rationalEq_trans (rationalEq_of_eq (pull_at _ _ _ _ _))
    (h.andE₁.wk.impE .hyp0))) h.andE₂

theorem sum_copies (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (perm : Γ ⊢[PRAAx] permutes R S (factorSize side q p d f) w)
    (read : Γ ⊢[PRAAx] copies side F H R q p d f x y w) :
    Γ ⊢[PRAAx] sum F (total q p d f) x ≐
      multiply (natCode (factorSize (!side) q p d f)) (sum H (factorSize side q p d f) y) := by
  refine (sum_lifted hq hp ?_).eqTrans (multiply_congr (.eqRefl _) (pull_sum _ _ perm))
  unfold lifted
  ipra_enter [hi] using [subst_factorRank,subst_inst2,subst_rationalEq]
  exact rationalEq_trans (rationalEq_of_eq (pull_at _ _ _ _ _)) (read.allOpen.wk.impE hi)

#print axioms sum_slice
#print axioms sum_copies

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
