import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelFrameImages

/-! # Image indices in kernel coordinates

A choice of representative can change both on entering and on leaving
kernel coordinates. The embedding reflects equality of images, so both
round trips preserve indices.
-/

set_option autoImplicit false
set_option maxHeartbeats 920000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p l k d j U S B V i m W Y : PTm n}

def mapIndex (p l k d j U S B V i : PTm n) :=
  index p l d j U B (mul p l k (d*j) V (representative p k d j S B i))

ipra_subst mapIndex [subst_index,subst_mul,subst_representative]

theorem mapIndex_of_member {A : PTm n} (hp : Γ ⊢[PRAAx] le two p)
    (sv : Γ ⊢[PRAAx] frameTest p l k V ≐ one)
    (stable : Γ ⊢[PRAAx] mul p l l k U V ≐ mul p l k k V S)
    (a : Γ ⊢[PRAAx] member p k d j S B A) :
    Γ ⊢[PRAAx] mapIndex p l k d j U S B V (index p k d j S B A) ≐
      index p l d j U B (mul p l k (d*j) V A) := by
  have r := representative_spec (index_spec hp a).andE₁
  exact (index_mul_iff hp sv stable r.andE₁ a).andE₂.impE r.andE₂

theorem to_kernel (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (hi : Γ ⊢[PRAAx] lt i (count p l d j U B))
    (kill : Γ ⊢[PRAAx] mul p m l (d*j) Y (representative p l d j U B i) ≐ zero) :
    let k := nullity p m l Y
    let S := kernelAction p m l Y U
    let V := kernelBasis p m l Y
    let r := mapIndex p k l d j S U B (frameInverse p l k V) i
    Γ ⊢[PRAAx] lt r (count p k d j S B) ⋏ mapIndex p l k d j U S B V r ≐ i := by
  have sv := (nullity_spec m l Y hp.andE₁).andE₁.andE₂.andE₁
  have x := representative_spec hi
  have a := kernel_pull hp e x.andE₁ kill
  have back := mapIndex_of_member hp.andE₁ sv (kernelAction_spec hp e) a.andE₁
  ipra_rw [a.andE₂] at back using [subst_index]
  exact .andI (index_spec hp.andE₁ a.andE₁).andE₁ (back.eqTrans x.andE₂)

theorem from_kernel (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (hi : Γ ⊢[PRAAx] lt i (count p (nullity p m l Y) d j (kernelAction p m l Y U) B)) :
    let k := nullity p m l Y
    let S := kernelAction p m l Y U
    let V := kernelBasis p m l Y
    let r := mapIndex p l k d j U S B V i
    Γ ⊢[PRAAx] lt r (count p l d j U B) ⋏
      mul p m l (d*j) Y (representative p l d j U B r) ≐ zero ⋏
      mapIndex p k l d j S U B (frameInverse p l k V) r ≐ i := by
  have sv := (nullity_spec m l Y hp.andE₁).andE₁.andE₂.andE₁
  have a := representative_spec hi
  have v := kernel_push hp e a.andE₁
  have hr := (index_spec hp.andE₁ v.andE₁).andE₁
  have x := representative_spec hr
  have kill := kill_of_index hp.andE₁ v.andE₁ x.andE₁ x.andE₂.eqSymm v.andE₂.andE₁
  have back := kernel_pull hp e x.andE₁ kill
  refine .andI hr (.andI kill (Prf.eqTrans ?_ a.andE₂))
  apply (index_mul_iff hp.andE₁ sv (kernelAction_spec hp e) back.andE₁ a.andE₁).andE₁.impE
  ipra_rw [back.andE₂] using [subst_index]
  exact x.andE₂

#print axioms mapIndex_of_member
#print axioms to_kernel
#print axioms from_kernel

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
