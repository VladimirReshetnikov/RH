import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalKernels
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Keeping a separated multiplier after a kernel step

Suppose T and S belong to A and have separating witnesses at p.
Then TS = p(RS + WT), with the quotient still in A. Thus S belongs
to the kernel cut out by T on A. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p S U V R W : PTm n}
open RationalAlgebraQuotient (view)

theorem separated_multiplier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (mt : Γ ⊢[PRAAx] latticeMem A d T)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (ms : Γ ⊢[PRAAx] latticeMem A d S)
    (sep : Γ ⊢[PRAAx] separates E e d T p S p U V R W) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T p) d S := by
  unfold separates at sep
  ipra_rcases sep as ⟨_,_,ir,iw,split,tu,sv⟩
  have base := ord.andE₂.andE₁
  have rs := integer_product base ir is'
  have wt := integer_product base iw it
  have sum := ideal_add a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    rs (ideal_left ord a ir is' ms) wt (ideal_left ord a iw it mt)
  refine kernel_member ord a it hp is' ms (integer_add rs wt) sum ?_
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [split,tu,sv]
  linear_combination view c S * tu + view c T * sv - view c T * view c S * split

#print axioms separated_multiplier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
