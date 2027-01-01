import IPRADerivations.Core.BlockSum
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.Permutation
import IPRADerivations.Foundations.PermutationTables
import IPRADerivations.Foundations.QuotientCoordinates

/-! # Permuting equal-width blocks

A permutation of M sites acts on M*T coordinates by moving each
block as a whole. The width and the two tables are runtime data.
No positivity hypothesis is needed, even when T is zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.PermutationBlocks

open_ipra
open MasterCertificate (entry entry_congr subst_entry)
open PermutationTables (siteMap sitePermutation site_map_at subst_siteMap)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B M T i : PTm n}

def block (A T i : PTm n) := entry A (quo i T) * T + rem i T

def key (T A B : PTm n) := pairT T (pairT A B)

ipra_subst block [quo,rem,subst_entry]
ipra_subst key

def forward : PTm 2 := block (fstT (sndT (var 1))) (fstT (var 1)) (var 0)
def backward : PTm 2 := block (sndT (sndT (var 1))) (fstT (var 1)) (var 0)

theorem forward_at (T A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 forward i (key T A B) ≐ block A T i := by
  ipra_eval [forward,key,subst_block]

theorem backward_at (T A B i : PTm n) :
    Γ ⊢[PRAAx] inst2 backward i (key T A B) ≐ block B T i := by
  ipra_eval [backward,key,subst_block]

theorem block_index (A p : PTm n) (hi : Γ ⊢[PRAAx] lt i T) :
    Γ ⊢[PRAAx] block A T (p*T+i) ≐ entry A p*T+i := by
  have qr := BlockSum.qr_block (i := p) (Common.pos_of_one_le (le_trans (Common.one_le_succ _) hi)) hi
  exact congrAdd (congrMul (entry_congr (.eqRefl _) qr.andE₁) (.eqRefl _)) qr.andE₂

theorem block_inverse (perm : Γ ⊢[PRAAx] siteMap B A M) (hi : Γ ⊢[PRAAx] lt i (M*T)) :
    Γ ⊢[PRAAx] lt (block B T i) (M*T) ⋏ block A T (block B T i) ≐ i := by
  have qr := QuotientCoordinates.bounds _ _ _ hi
  have h := site_map_at _ _ _ _ perm qr.andE₁
  refine .andI (Order.mul_add_lt_mul h.andE₁ qr.andE₂) ?_
  exact (block_index A (entry B (quo i T)) qr.andE₂).eqTrans
    ((congrAdd ((congrMul h.andE₂ (.eqRefl _)).eqTrans (mul_comm _ _)) (.eqRefl _)).eqTrans
      (div_mod_eq i T).eqSymm)

theorem invAll_of_siteMap (T : PTm n) (perm : Γ ⊢[PRAAx] siteMap B A M) :
    Γ ⊢[PRAAx] Permutation.invAll forward backward (M*T) (key T A B) := by
  unfold Permutation.invAll
  ipra_enter [hi] with [perm] using [subst_key,subst_siteMap]
  ipra_rw* [backward_at,forward_at] using [subst_inst2]
  exact block_inverse perm hi

theorem invAll (T : PTm n) (perm : Γ ⊢[PRAAx] sitePermutation A B M) :
    Γ ⊢[PRAAx] Permutation.invAll forward backward (M*T) (key T A B) :=
  invAll_of_siteMap T perm.andE₂

#print axioms subst_block
#print axioms subst_key
#print axioms forward_at
#print axioms backward_at
#print axioms block_index
#print axioms block_inverse
#print axioms invAll_of_siteMap
#print axioms invAll

end LeanProofs.IPRA.Foundations.PermutationBlocks
