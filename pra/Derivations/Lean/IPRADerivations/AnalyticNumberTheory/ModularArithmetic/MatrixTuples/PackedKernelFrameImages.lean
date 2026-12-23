import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameImageEmbedding
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelRestriction

/-! # Ambient frames killed by an intertwiner

For Y of shape m by l, nullity_spec supplies a bounded l by k frame V
of the kernel, where k is the prime-field nullity. Its computed left
inverse recovers the coordinates of every frame killed by Y. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages

open_ipra exports
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p m l d j U W B Y A X : PTm n}

theorem kernel_push (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (a : Γ ⊢[PRAAx] member p (nullity p m l Y) d j (kernelAction p m l Y U) B A) :
    let k := nullity p m l Y
    let V := kernelBasis p m l Y
    let M := mul p l k (d*j) V A
    Γ ⊢[PRAAx] member p l d j U B M ⋏ mul p m l (d*j) Y M ≐ zero ⋏
      mul p k l (d*j) (frameInverse p l k V) M ≐ A := by
  have h := (nullity_spec m l Y hp.andE₁).andE₁
  have sv := h.andE₂.andE₁
  have pos := le_trans Common.one_le_two hp.andE₁
  exact .andI (member_mul hp.andE₁ sv (kernelAction_spec hp e) a) (.andI
    ((mul_assoc _ _ _ _ _ _ _ pos).eqSymm.eqTrans
      ((mul_eq _ _ _ _ h.andE₂.andE₂ (.eqRefl _)).eqTrans (zero_mul_matrix _ _ _ _ pos)))
    (frame_recovers hp.andE₁ (frameInverse_spec sv).andE₂ a.andE₁))

theorem kernel_pull (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] mul p m m l W Y ≐ mul p m l l Y U)
    (x : Γ ⊢[PRAAx] member p l d j U B X) (kill : Γ ⊢[PRAAx] mul p m l (d*j) Y X ≐ zero) :
    let k := nullity p m l Y
    let V := kernelBasis p m l Y
    let A := mul p k l (d*j) (frameInverse p l k V) X
    Γ ⊢[PRAAx] member p k d j (kernelAction p m l Y U) B A ⋏ mul p l k (d*j) V A ≐ X := by
  have h := nullity_spec m l Y hp.andE₁
  have f := maximalKernel_matrix hp h x.andE₁ kill
  exact .andI (member_of_mul hp.andE₁ h.andE₁.andE₂.andE₁ (kernelAction_spec hp e)
    (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hp.andE₁)) x f) f

#print axioms kernel_push
#print axioms kernel_pull

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle.FrameImages
