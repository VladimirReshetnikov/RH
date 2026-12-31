import IPRADerivations.Foundations.SignedRowCongruence
import IPRADerivations.Foundations.SignedSumLemmas
import IPRADerivations.DiophantineNumberTheory.SignedMultiples

/-! # Common factors in signed rows and divisibility tests -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The same quotient witnesses divisibility before and after cancellation. -/
theorem zero_multiple_iff {H K : PTm n} {u v : ZT n}
    (hh : Γ ⊢[PRAAx] le one H) (hk : Γ ⊢[PRAAx] le one K)
    (e : Γ ⊢[PRAAx] ZT.eq u (ZT.ofNat H * v)) :
    Γ ⊢[PRAAx] Fm.iff (remainder u (H*K) ≐ zero) (remainder v K ≐ zero) := by
  have p := Common.one_le_mul _ _ hh hk
  refine .iffI ?_ ?_
  · ipra_enter [h] with [hh,hk,e,p]
    refine zero_of_multiple (quotient u (H*K)) hk (ZT.cancel_pos (Common.pos_of_one_le hh) ?_)
    ipra_zlc multiple_of_zero p h - e
  · ipra_enter [h] with [hk,e,p]
    refine zero_of_multiple (quotient v K) p ?_
    ipra_zlc e + 𝔞 H * multiple_of_zero hk h

#print axioms zero_multiple_iff

end LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean

namespace LeanProofs.IPRA.ZB

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_up_signed {m : ℕ} (σ : Fin n → PTm m) (c : ZT n) :
    (c.subst fun i => var i.succ).subst (Syn.up σ) =
      (c.subst σ).subst (fun i => var i.succ) :=
  congrArg₂ ZT.mk (Syn.subst_up_shift σ c.pos) (Syn.subst_up_shift σ c.neg)

ipra_subst multiple [subst_up_signed,subst_val,ZT.subst_eq,ZT.subst_mul]

/-- A rectangular matrix preserves a common scalar factor of its input column. -/
theorem action_multiple (R f r : ZB) (M N p x y : PTm n) (c : ZT n)
    (h : Γ ⊢[PRAAx] multiple f r N x y c) :
    Γ ⊢[PRAAx] multiple (action R f) (action R r) M
      (actionArgs N p x) (actionArgs N p y) c := by
  unfold multiple
  ipra_enter [_hi] with [h] using [subst_multiple,subst_actionArgs]
  have row := dot_multiple f r R _ _ _ (pairT (var 0) (Syn.shift p)) _ h
  apply ZT.derive
  rw [ZT.toZ_mul,ZT.toZ_eq (action_at R f _ _ _ _),ZT.toZ_eq (action_at R r _ _ _ _)]
  simpa only [ZT.toZ_mul,Syn.shift] using ZT.toZ_eq row

#print axioms subst_multiple
#print axioms action_multiple

end LeanProofs.IPRA.ZB
