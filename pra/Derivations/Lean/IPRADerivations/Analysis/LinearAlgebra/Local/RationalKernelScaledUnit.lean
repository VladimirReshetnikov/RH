import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions

/-! # Keeping the scaled unit in a kernel

For a multiplier T in the ideal, the equation T(pe) = pT
already has the required quotient in the ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T p S U V R W : PTm n}
open RationalImageTransport (integer_scale)

theorem kernel_scaled_unit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (mt : Γ ⊢[PRAAx] latticeMem A d T)
    (mem : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode p) e d one)) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d T p) d (scaleMat (natCode p) e d one) := by
  refine kernel_member ord a it hp (integer_scale p ord.andE₂.andE₂.andE₁) mem it mt ?_
  have c := ord.andE₁.andE₁
  ipra_alg_expr c

#print axioms kernel_scaled_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
