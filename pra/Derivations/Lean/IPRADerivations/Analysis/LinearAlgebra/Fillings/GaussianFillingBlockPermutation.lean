import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBlocks
import IPRADerivations.Foundations.PermutationBlocks

/-! # Permuting a family of square matrices

Each group occupies a block of N² consecutive Gaussian coordinates.
Permuting the groups preserves both indices of a matrix entry. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingBlocks

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationTables (siteMap sitePermutation site_map_at)
open LeanProofs.IPRA.Foundations.PermutationBlocks
open GaussianFillingAction (coordinateCount coordinateIndex coordinateLength_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N A B p i j : PTm n}

theorem coordinate_invAll (N : PTm n) (perm : Γ ⊢[PRAAx] sitePermutation A B M) :
    Γ ⊢[PRAAx] Permutation.invAll forward backward (coordinateCount (groups M N) M)
      (key (N*N) A B) := by
  ipra_rw [coordinate_count] using [Permutation.subst_invAll]
  exact invAll _ perm

theorem coordinate_prefix (N : PTm n) (hp : Γ ⊢[PRAAx] le p M) :
    Γ ⊢[PRAAx] coordinateCount (groups M N) p ≐ p*(N*N) := by
  apply LeanProofs.IPRA.SumTactics.sum_const_of
  ipra_enter [hl] with [hp] using [subst_groups]
  rw [coordinateLength_at]
  ipra_scope l sh Δ shifting [N]
  have e := groups_at N' (lt_of_lt_of_le hl hp)
  exact congrMul e e

theorem coordinate_index (N i j : PTm n) (hp : Γ ⊢[PRAAx] lt p M) :
    Γ ⊢[PRAAx] coordinateIndex (groups M N) p i j ≐ p*(N*N)+(j*N+i) :=
  congrAdd (coordinate_prefix N (le_of_lt hp))
    (congrAdd (congrMul (.eqRefl _) (groups_at _ hp)) (.eqRefl _))

theorem block_coordinate (perm : Γ ⊢[PRAAx] siteMap A B M)
    (hp : Γ ⊢[PRAAx] lt p M) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] block A (N*N) (coordinateIndex (groups M N) p i j) ≐
      coordinateIndex (groups M N) (entry A p) i j := by
  ipra_rw [coordinate_index N i j hp] using [subst_block]
  exact (block_index A p (Order.mul_add_lt_mul hj hi)).eqTrans
    (coordinate_index N i j (site_map_at _ _ _ _ perm hp).andE₁).eqSymm

theorem forward_coordinate (perm : Γ ⊢[PRAAx] sitePermutation A B M)
    (hp : Γ ⊢[PRAAx] lt p M) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 forward (coordinateIndex (groups M N) p i j) (key (N*N) A B) ≐
      coordinateIndex (groups M N) (entry A p) i j :=
  (forward_at _ _ _ _).eqTrans (block_coordinate perm.andE₁ hp hi hj)

theorem backward_coordinate (perm : Γ ⊢[PRAAx] sitePermutation A B M)
    (hp : Γ ⊢[PRAAx] lt p M) (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst2 backward (coordinateIndex (groups M N) p i j) (key (N*N) A B) ≐
      coordinateIndex (groups M N) (entry B p) i j :=
  (backward_at _ _ _ _).eqTrans (block_coordinate perm.andE₂ hp hi hj)

#print axioms coordinate_invAll
#print axioms coordinate_prefix
#print axioms coordinate_index
#print axioms block_coordinate
#print axioms forward_coordinate
#print axioms backward_coordinate

end LeanProofs.IPRA.Analysis.GaussianFillingBlocks
