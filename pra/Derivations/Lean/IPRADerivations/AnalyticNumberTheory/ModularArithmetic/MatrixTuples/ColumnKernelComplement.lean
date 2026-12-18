import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRectangularBasis

/-! # Image bases from a complement of the computed kernel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m d k A V W X R l : PTm n}

theorem complement_kernel (hp : Γ ⊢[PRAAx] Primes.prime p)
    (h : Γ ⊢[PRAAx] maximalKernel p m d k A V)
    (v : Γ ⊢[PRAAx] PackedRectangle.mul p l d k R V ≐ zero)
    (w : Γ ⊢[PRAAx] PackedRectangle.mul p l d l R W ≐ unit p l)
    (hx : Γ ⊢[PRAAx] lt X (size p l one))
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p m l one (PackedRectangle.mul p m d l A W) X ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  have u := le_trans Common.one_le_two hp.andE₁
  exact (frame_recovers hp.andE₁ w hx).eqSymm.eqTrans
    (maximalKernel_killed hp h (mul_lt _ _ _ _ _ u)
      ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqSymm.eqTrans e) v)

theorem complement_frame (hf : Γ ⊢[PRAAx] field p m) (hl : Γ ⊢[PRAAx] le l m)
    (h : Γ ⊢[PRAAx] maximalKernel p m d k A V)
    (v : Γ ⊢[PRAAx] PackedRectangle.mul p l d k R V ≐ zero)
    (w : Γ ⊢[PRAAx] PackedRectangle.mul p l d l R W ≐ unit p l) :
    Γ ⊢[PRAAx] frameTest p m l (PackedRectangle.mul p m d l A W) ≐ one := by
  refine frame_of_kernel hf hl (mul_lt _ _ _ _ _ (le_trans Common.one_le_two hf.andE₁)) ?_
  ipra_enter [hx,e] with [hf,h,v,w] using [subst_field,subst_maximalKernel,subst_size,subst_mul,subst_unit]
  exact complement_kernel hf.andE₂.andE₂ h v w hx e

theorem kernel_supplement_frame (hf : Γ ⊢[PRAAx] field p m) (hd : Γ ⊢[PRAAx] field p d)
    (hl : Γ ⊢[PRAAx] le (monus d k) m) (h : Γ ⊢[PRAAx] maximalKernel p m d k A V) :
    Γ ⊢[PRAAx] frameTest p m (monus d k) (PackedRectangle.mul p m d (monus d k)
      A (supplement p d k V)) ≐ one := by
  have hk := kernelFrame_width hd.andE₁ h.andE₁
  have a := supplement_basis hd hk h.andE₁.andE₁ h.andE₁.andE₂.andE₁
  have b := horizontal_frame_parts hd.andE₁ (eq_add_of_le hk) h.andE₁.andE₁ a.andE₁ a.andE₂
  exact complement_frame hf hl h b.andE₂.andE₁ b.andE₂.andE₂

theorem frame_of_nullity_zero (hf : Γ ⊢[PRAAx] field p m) (hd : Γ ⊢[PRAAx] le d m)
    (ha : Γ ⊢[PRAAx] lt A (size p m d)) (hz : Γ ⊢[PRAAx] nullity p m d A ≐ zero) :
    Γ ⊢[PRAAx] frameTest p m d A ≐ one := by
  have h := nullity_spec m d A hf.andE₁
  have r := width_zero h.andE₁.andE₁ hz
  refine frame_of_kernel hf hd ha ?_
  ipra_enter [hx,e] with [hf,h,r] using [subst_field,subst_maximalKernel,subst_size,subst_mul,
    subst_nullity,subst_kernelBasis]
  exact (unit_mul hf.andE₁ hx).eqSymm.eqTrans (maximalKernel_killed hf.andE₂.andE₂ h hx e
    ((mul_eq _ _ _ _ (.eqRefl _) r).eqTrans (PackedRectangle.mul_zero _ _ _ _ (le_trans Common.one_le_two hf.andE₁))))

#print axioms complement_frame
#print axioms kernel_supplement_frame
#print axioms frame_of_nullity_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
