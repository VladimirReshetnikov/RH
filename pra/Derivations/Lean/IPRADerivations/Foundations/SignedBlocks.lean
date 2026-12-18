import IPRADerivations.Core.BlockSum
import IPRADerivations.Foundations.SignedInjection
import IPRADerivations.Foundations.SignedIncidence
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Signed block sums and cancellation after uniform repetition -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.SignedBlocks

open_ipra exports
open BlockSum
open BoundedInverse
open SignedSampledColumns (sample sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N L x y z i : PTm n} {P : PTm 2} {f g : ZB}

/-- The sum over a block, parameterized by its length and the original data. -/
def blocks (f : ZB) : ZB := ⟨blkB f.pos,blkB f.neg⟩

theorem blocks_at (f : ZB) (i N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((blocks f).val i (pairT N x)) ((ZB.offZB f).sum N (pairT (i * N) x)) :=
  ZT.eq_of_parts (blk_at _ _ _ _) (blk_at _ _ _ _)

theorem blocks_sum (f : ZB) (M N x : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (f.sum (M * N) x) ((blocks f).sum M (pairT N x)) :=
  ZT.eq_of_parts (block_sum _ _ _ _) (block_sum _ _ _ _)

def repeats (f g : ZB) (N L x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L) ⟶
    ZT.eq (f.val (var 0) (Syn.shift x)) (g.val (rem (var 0) (Syn.shift N)) (Syn.shift y)))

ipra_subst repeats [Syn.shift_subst,Syn.subst_shift,rem,ZT.subst_eq,ZB.subst_val]

theorem repeats_at (h : Γ ⊢[PRAAx] repeats f g N L x y) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] ZT.eq (f.val i x) (g.val (rem i N) y) := by
  unfold repeats at h
  have h' : Γ ⊢[PRAAx] lt i L ⟶ ZT.eq (f.val i x) (g.val (rem i N) y) := by
    simpa only [Fm.subst_imp,subst_lt,ZT.subst_eq,ZB.subst_val,rem,subst_ap2,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact h'.impE hi

theorem repeated_sum (hn : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hl : Γ ⊢[PRAAx] L ≐ M * N)
    (h : Γ ⊢[PRAAx] repeats f g N L x y) :
    Γ ⊢[PRAAx] ZT.eq (f.sum L x) (ZT.ofNat M * g.sum N y) := by
  apply ZT.derive
  rw [ZB.toZ_sum_bound_congr _ hl,ZT.toZ_eq (blocks_sum _ _ _ _),ZT.toZ_mul]
  refine SignedIncidence.constant_sum ?_
  ipra_enter [hi] with [h,hl,hn] using [subst_repeats,ZB.subst_sum]
  apply ZT.derive
  rw [ZT.toZ_eq (blocks_at _ _ _ _)]
  apply ZB.toZ_sum_congr
  ipra_enter [hj] with [h,hl,hn,hi] using [subst_repeats,ZB.subst_val]
  apply ZT.derive
  have k := FiniteSetExponential.pair_lt hi hj
  have q := repeats_at h (lt_congr (.eqRefl _) hl.eqSymm k)
  rw [ZT.toZ_eq (ZB.offZB_val _ _ _ _),ZT.toZ_eq q]
  apply ZT.toZ_eq
  have t := FiniteSetExponential.pair_snd (i:=var 1) hn hj
  exact ZT.eq_of_parts (congrInst2 g.pos t (.eqRefl _)) (congrInst2 g.neg t (.eqRefl _))

theorem cancel_repeated (hm : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (hn : Γ ⊢[PRAAx] N ≐ succ (pred N)) (hl : Γ ⊢[PRAAx] L ≐ M * N)
    (b : Γ ⊢[PRAAx] boundedRange P L z) (h : Γ ⊢[PRAAx] boundedInjective P L z)
    (e : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      ZT.eq (f.val (inst2 P (var 0) (Syn.shift z)) (Syn.shift x))
        (g.val (rem (var 0) (Syn.shift N)) (Syn.shift y))))
    (s : Γ ⊢[PRAAx] ZT.eq (f.sum L x) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] ZT.eq (g.sum N y) (ZT.ofNat zero) := by
  have a : Γ ⊢[PRAAx] ZT.eq (f.sum L x) ((sample P f).sum L (pairT z x)) := by
    refine SignedInjection.sum_eq b h ?_
    ipra_enter [_hi] using [ZB.subst_val,subst_inst2]
    exact ZT.derive (ZT.toZ_eq (sample_at _ _ _ _ _)).symm
  have r : Γ ⊢[PRAAx] repeats (sample P f) g N L (pairT z x) y := by
    unfold repeats
    ipra_enter [hi] using [ZB.subst_val]
    apply ZT.derive
    rw [ZT.toZ_eq (sample_at _ _ _ _ _)]
    exact ZT.toZ_eq (e.allOpen.wk.impE hi)
  apply ZT.cancel_pos hm
  apply ZT.derive
  rw [← ZT.toZ_eq (repeated_sum hn hl r),← ZT.toZ_eq a,ZT.toZ_eq s,ZT.toZ_mul]
  simp

#print axioms blocks_sum
#print axioms repeated_sum
#print axioms cancel_repeated

end LeanProofs.IPRA.Foundations.SignedBlocks
