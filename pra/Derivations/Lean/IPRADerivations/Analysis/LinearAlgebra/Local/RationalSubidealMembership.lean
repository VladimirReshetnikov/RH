import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalInclusion

/-! # Subideal membership depends only on the principal ideal

Reduction to a selected generator may change the column. Closure
under integral multiples transports the subideal test across this
change in either direction. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A X Y : PTm n}

theorem ideal_of_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] principalMem E d X Y) (mem : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] latticeMem A d Y := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,_,_,hd⟩
  unfold fullIdeal at a
  ipra_rcases a as ⟨ia,pa,stable⟩
  have q := principal_quotient base ix (norm_nonzero field lx) iy h
  exact latticeMem_congr ia pa hd (integer_product base ix q.andE₁) iy q.andE₂
    (ideal_product field.andE₁ base ia pa hd stable ix mem q.andE₁)

theorem ideal_mem_iff (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (h : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem A d X) (latticeMem A d Y) :=
  .iffI (.impI (ideal_of_multiple ord.wk a.wk ix.wk lx.wk iy.wk h.andE₁.wk Prf.hyp0))
    (.impI (ideal_of_multiple ord.wk a.wk iy.wk ly.wk ix.wk h.andE₂.wk Prf.hyp0))

theorem principal_relative_size (A : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (ly : Γ ⊢[PRAAx] neg (vecZero Y d))
    (h : Γ ⊢[PRAAx] samePrincipal E d X Y) :
    Γ ⊢[PRAAx] relativeSize E A d X ≐ relativeSize E A d Y := by
  have field := ord.andE₁
  have eq := principal_norm_eq field.andE₁.andE₁ ord.andE₂.andE₁ ix
    (norm_nonzero field lx) iy (norm_nonzero field ly) h
  unfold relativeSize
  ipra_rw [eq] using [subst_quo]

#print axioms ideal_of_multiple
#print axioms ideal_mem_iff
#print axioms principal_relative_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
