import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # Ideal membership of a nonempty orbit product

The first factor belongs to the ideal. The remaining factor only
needs to be integral, so the action need not preserve the ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_image subst_latticeMem)
open RationalCyclicProduct (orbitProduct subst_orbitProduct orbitProduct_integer orbitProduct_succ)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matEq_symm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D B S X N : PTm n}

theorem orbitProduct_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (b : Γ ⊢[PRAAx] fullIdeal E B d) (is' : Γ ⊢[PRAAx] integerRect S d d)
    (hn : Γ ⊢[PRAAx] le one N) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem B d X) :
    Γ ⊢[PRAAx] latticeMem B d (orbitProduct E e S d X N) := by
  have step : Γ ⊢[PRAAx] N ≐ succ (monus N one) := (eq_add_of_le hn).eqTrans (by ipra_ring)
  ipra_rw [step] using [subst_latticeMem,subst_orbitProduct]
  have f := fullIdeal_factor ord b ix mx
  have integral (j : PTm n) :=
    orbitProduct_integer j ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ is' ix
  exact latticeMem_image b.andE₁ b.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    f.andE₁ f.andE₂ (integer_mul is' (integral (monus N one))) (integral (succ (monus N one)))
    (matEq_symm (orbitProduct_succ E e S d X (monus N one)))

#print axioms orbitProduct_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
