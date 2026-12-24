import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierExchange

/-! # Interchanging two multiplication kernels

If TZ = mU and both Z and U belong to the S-kernel, their quotients
SZ/p and SU/p satisfy the same T relation. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m S p Z : PTm n}

theorem kernel_interchange (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (hit : Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d S p) d T m) d Z) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d T m) d S p) d Z := by
  ipra_rcases kernel_image ord (kernel_full ord a is' hp) it hm iz hit as ⟨hz,iu,hu,tz⟩
  ipra_rcases kernel_image ord a is' hp iz hz as ⟨mz,iw,mw,sz⟩
  ipra_rcases kernel_image ord a is' hp iu hu as ⟨mu,iv,mv,su⟩
  have z := kernel_member ord a it hm iz mz iu mu tz
  have w := kernel_member ord a it hm iw mw iv mv (exchange ord.andE₁.andE₁ hp sz su tz)
  exact kernel_member ord (kernel_full ord a it hm) is' hp iz z iw w sz

#print axioms kernel_interchange

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
