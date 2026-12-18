import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit

/-!
# Replacing terms in a matrix sum by blocks of equal length

No permutation or disjointness certificate is needed. A block of
N terms starts at offset N·i and can be compared directly with the
old summand at i.
-/

set_option autoImplicit false
set_option maxHeartbeats 830000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_assoc matAdd_congr_matEq matAdd_zero_right)
open RationalGreedySubspaceSelection (matSum subst_matSum matSum_zero matSum_succ)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {m N x y i d : PTm n}

def shifted (F : PTm 2) : PTm 2 := inst2 F (fstT (var 1) + var 0) (sndT (var 1))

theorem shifted_at (F : PTm 2) (b x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (shifted F) j (pairT b x) ≐ inst2 F (b+j) x := by
  ipra_eval [shifted,subst_inst2]
  exact congrInst2 F (congrAdd (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

def chunk (F : PTm 2) (m x b N : PTm n) := matSum (shifted F) N (pairT b x) m
ipra_subst chunk [subst_matSum]

theorem split_sum (F : PTm 2) (m x b N : PTm n) :
    Γ ⊢[PRAAx] matEq (matSum F (b+N) x m)
      (matAdd (matSum F b x m) (chunk F m x b N) m m) m m := by
  ipra_binduct N using [subst_matEq,subst_matAdd,subst_matSum,subst_chunk]
  · ipra_rw [add_zero] using [subst_matEq,subst_matSum]
    exact matEq_symm (matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matSum_zero _ _ _))
      (matAdd_zero_right _ _ _))
  · ipra_step [ih] using [subst_matEq,subst_matAdd,subst_matSum,subst_chunk]
    ipra_rw [add_succ] using [subst_matEq,subst_matSum]
    refine matEq_trans (matSum_succ _ _ _ _) (matEq_trans (matAdd_congr_matEq ih
      (matEq_of_eq (shifted_at F _ _ _).eqSymm)) ?_)
    exact matEq_trans (matAdd_assoc _ _ _ _ _) (matAdd_congr_matEq (matEq_refl _ _ _)
      (matEq_symm (matSum_succ _ _ _ _)))

def blockExpansion (F G : PTm 2) (m x y d N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    matEq (chunk F (Syn.shift m) (Syn.shift x) (Syn.shift N * var 0) (Syn.shift N))
      (inst2 G (var 0) (Syn.shift y)) (Syn.shift m) (Syn.shift m))
ipra_subst blockExpansion [subst_matEq,subst_chunk,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem block_expansion_at (h : Γ ⊢[PRAAx] blockExpansion F G m x y d N) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] matEq (chunk F m x (N*i) N) (inst2 G i y) m m := by
  ipra_elim h at i with [hi] using [blockExpansion,subst_matEq,subst_chunk,subst_inst2]

theorem sum_blocks (h : Γ ⊢[PRAAx] blockExpansion F G m x y d N) :
    Γ ⊢[PRAAx] matEq (matSum F (N*d) x m) (matSum G d y m) m m := by
  ipra_binduct_upto d using [subst_matEq,subst_matSum]
  · ipra_rw [mul_zero] using [subst_matEq,subst_matSum]
    exact matEq_trans (matSum_zero _ _ _) (matEq_symm (matSum_zero _ _ _))
  · ipra_step [ih,hi] with [h] using [subst_matEq,subst_matSum,subst_blockExpansion]
    ipra_rw [mul_succ] using [subst_matEq,subst_matSum]
    exact matEq_trans (split_sum _ _ _ _ _) (matEq_trans
      (matAdd_congr_matEq ih (block_expansion_at h hi)) (matEq_symm (matSum_succ _ _ _ _)))

#print axioms shifted_at
#print axioms split_sum
#print axioms block_expansion_at
#print axioms sum_blocks

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
