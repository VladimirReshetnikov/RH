import IPRADerivations.Foundations.SignedBlocks

/-! # Cancelling a signed sum in blocks after an injective reindexing -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedSplit

open_ipra exports
open BoundedInverse
open SignedSampledColumns (sample sample_at)
open SignedBlocks (blocks_at blocks_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N L x z : PTm n} {P : PTm 2} {f : ZB}

def block (P : PTm 2) (f : ZB) := ZB.offZB (sample P f)

def params (N z x i : PTm n) := pairT (i * N) (pairT z x)

ipra_subst params

theorem block_at (P : PTm 2) (f : ZB) (N z x i j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((block P f).val j (params N z x i)) (f.val (inst2 P (i * N + j) z) x) := by
  apply ZT.derive
  unfold block params
  rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _)]
  exact ZT.toZ_eq (sample_at _ _ _ _ _)

theorem cancel (hl : Γ ⊢[PRAAx] L ≐ M * N)
    (b : Γ ⊢[PRAAx] boundedRange P L z) (h : Γ ⊢[PRAAx] boundedInjective P L z)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      ZT.eq ((block P f).sum (Syn.shift N) (params (Syn.shift N) (Syn.shift z) (Syn.shift x) (var 0)))
        (ZT.ofNat zero))) :
    Γ ⊢[PRAAx] ZT.eq (f.sum L x) (ZT.ofNat zero) := by
  have a : Γ ⊢[PRAAx] ZT.eq (f.sum L x) ((sample P f).sum L (pairT z x)) := by
    refine SignedInjection.sum_eq b h ?_
    ipra_enter [_hi] using [ZB.subst_val,subst_inst2]
    exact ZT.derive (ZT.toZ_eq (sample_at _ _ _ _ _)).symm
  apply ZT.derive
  rw [ZT.toZ_eq a,ZB.toZ_sum_bound_congr _ hl,ZT.toZ_eq (blocks_sum _ _ _ _)]
  refine (ZB.toZ_sum_zero_of_all _ _ _ ?_).trans (by simp)
  ipra_enter [hi] using [ZT.subst_eq,ZB.subst_val,ZT.subst_ofNat]
  apply ZT.derive
  rw [ZT.toZ_eq (blocks_at _ _ _ _)]
  exact ZT.toZ_eq (e.allOpen.wk.impE hi)

#print axioms block_at
#print axioms cancel

end LeanProofs.IPRA.Foundations.SignedSplit
