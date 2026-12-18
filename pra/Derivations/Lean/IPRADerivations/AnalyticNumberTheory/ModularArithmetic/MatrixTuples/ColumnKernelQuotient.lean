import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKernelFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSelectorFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnKernelComplement

/-! # Factoring linear maps that kill the common kernel of two projections -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field subst_field)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m d b t k s A V D M : PTm n}

def fromKernel (p m d k s A D V : PTm n) :=
  fromImage p m d s (monus d k) A D (supplement p d k V)

ipra_subst fromKernel [subst_fromImage,subst_supplement]

theorem through_kernel (hf : Γ ⊢[PRAAx] field p m) (hd : Γ ⊢[PRAAx] field p d)
    (hl : Γ ⊢[PRAAx] le (monus d k) m) (h : Γ ⊢[PRAAx] maximalKernel p m d k A V)
    (hD : Γ ⊢[PRAAx] lt D (size p s d)) (e : Γ ⊢[PRAAx] PackedRectangle.mul p s d k D V ≐ zero) :
    Γ ⊢[PRAAx] PackedRectangle.mul p s m d (fromKernel p m d k s A D V) A ≐ D := by
  have hk := kernelFrame_width hd.andE₁ h.andE₁
  have b := supplement_basis hd hk h.andE₁.andE₁ h.andE₁.andE₂.andE₁
  exact kernel_factor hf.andE₁ (eq_add_of_le hk) h.andE₁.andE₁ b.andE₁ b.andE₂
    (kernel_supplement_frame hf hd hl h) h.andE₁.andE₂.andE₂ hD e

def restrictHead (p N b t s A : PTm n) := PackedRectangle.mul p s N b A (headIn p b t)

ipra_subst restrictHead [subst_mul,subst_headIn]

def throughHead (p N b t k s M D V : PTm n) :=
  fromKernel p t b k s (restrictHead p N b t t M) (restrictHead p N b t s D) V

ipra_subst throughHead [subst_fromKernel,subst_restrictHead]

theorem through_tail (hf : Γ ⊢[PRAAx] field p t) (hd : Γ ⊢[PRAAx] field p b)
    (hl : Γ ⊢[PRAAx] le (monus b k) t) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (h : Γ ⊢[PRAAx] maximalKernel p t b k (restrictHead p N b t t M) V)
    (hD : Γ ⊢[PRAAx] lt D (size p s N))
    (e : Γ ⊢[PRAAx] PackedRectangle.mul p s b k (restrictHead p N b t s D) V ≐ zero) :
    let Y := throughHead p N b t k s M D V
    let Z := tailDiff p N b t s D (PackedRectangle.mul p s t N Y M)
    Γ ⊢[PRAAx] D ≐ PackedRectangle.add p s N (PackedRectangle.mul p s t N Y M)
      (PackedRectangle.mul p s t N Z (tailOut p b t)) := by
  have u := le_trans Common.one_le_two hf.andE₁
  exact tail_factor hf.andE₁ hb hD ((PackedRectangle.mul_assoc _ _ _ _ _ _ _ u).eqTrans
    (through_kernel hf hd hl h (mul_lt _ _ _ _ _ u) e))

#print axioms through_kernel
#print axioms through_tail

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
