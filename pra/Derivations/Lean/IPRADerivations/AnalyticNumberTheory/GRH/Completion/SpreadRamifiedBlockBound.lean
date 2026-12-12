import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedBlocks
import IPRADerivations.Foundations.BoundedInductTactic

/-! At any stage, fixing the expanded coordinates leaves a block
of free coordinates. Each such block has at most the original mass. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (block subst_block block_step transform subst_transform)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bounded (x R N A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift R) ⟶ le (block (Syn.shift x) (var 0) (Syn.shift N)) (Syn.shift A))

ipra_subst bounded [Syn.subst_shift,Syn.shift_subst]

theorem read (x R N A p : PTm n) (h : Γ ⊢[PRAAx] bounded x R N A)
    (hp : Γ ⊢[PRAAx] lt p R) : Γ ⊢[PRAAx] le (block x p N) A := by
  have row : Γ ⊢[PRAAx] lt p R ⟶ le (block x p N) A := by
    ipra_simpa_inst [bounded,Fm.subst_imp,subst_lt,subst_le,subst_block] using h.allE p
  exact row.impE hp

theorem bound_next (x R N A z : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hN : Γ ⊢[PRAAx] le one N) (h : Γ ⊢[PRAAx] bounded x R (N*z) A) :
    Γ ⊢[PRAAx] bounded (transform (R*N) z x) (succ z*R) N A := by
  unfold bounded
  ipra_enter [hj] with [hR,hN,h] using [subst_bounded,subst_block,subst_transform]
  ipra_scope j sh Δ shifting [R,N,z,x,A]
  have pos := Common.pos_of_one_le hR
  ipra_rcases div_mod_at (x := j) pos as ⟨e,hp⟩
  have hi := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have index : Δ ⊢[PRAAx] j ≐ quo j R'*R'+rem j R' :=
    e.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  ipra_rw [index] using [block]
  exact le_trans (block_step x' _ _ _ _ _ (Common.one_le_mul _ _ hR hN) hi hp)
    (read _ _ _ _ _ h hp)

def tail (c z f i : PTm n) := c*pw z (monus f i)
ipra_subst tail

def invariant (c z f x i A : PTm n) :=
  bounded (stage c z f x i) (pw (succ z) i) (tail c z f i) A

ipra_subst invariant

theorem propagate (c z f x i A : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hi : Γ ⊢[PRAAx] lt i f)
    (h : Γ ⊢[PRAAx] invariant c z f x i A) :
    Γ ⊢[PRAAx] invariant c z f x (succ i) A := by
  let R := pw (succ z) i
  let N := tail c z f (succ i)
  have inSize : Γ ⊢[PRAAx] tail c z f i ≐ N*z := by
    unfold N tail
    ipra_rw [Common.monus_succ_of_lt hi,pw_succ]
    ipra_ring
  have size : Γ ⊢[PRAAx] rows c z f i ≐ R*N := by
    unfold rows R N tail
    ipra_ring
  have out : Γ ⊢[PRAAx] pw (succ z) (succ i) ≐ succ z*R :=
    (pw_succ _ _).eqTrans (mul_comm _ _)
  unfold invariant at h ⊢
  ipra_rw [inSize] at h using [subst_bounded]
  ipra_rw [advance,size,out] using [subst_bounded,subst_transform]
  exact bound_next _ _ _ _ _ (by ipra_pos using [R]) (by ipra_pos with [hc,hz] using [N,tail]) h

theorem bound (c z f x t A : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ht : Γ ⊢[PRAAx] le t f)
    (h : Γ ⊢[PRAAx] bounded x one (c*pw z f) A) :
    Γ ⊢[PRAAx] invariant c z f x t A := by
  ipra_binduct_upto t using [subst_invariant]
  · unfold invariant tail
    ipra_rw [initial,pw_zero,monus_zero] using [subst_bounded]
    exact h
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_invariant]
    exact propagate _ _ _ _ _ _ hc hz (lt_of_lt_of_le hi ht) ih

#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedTensor
