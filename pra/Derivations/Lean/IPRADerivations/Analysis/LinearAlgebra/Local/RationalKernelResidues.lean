import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelMultiples
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectProduct

/-! # The kernel index depends only on the residue of the multiplier

Use the algebra unit as the second factor in both directions. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey rectKey_congr)
open RationalStarAlgebraTraceForm (algCoords_regRep algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m T Z : PTm n}

theorem unit_multiple_key (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m) (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] rectKey Z d one m ≐ rectKey (algMul E d Z e) d one m :=
  (rectKey_congr hm (integer_product ord.andE₂.andE₁ iz ord.andE₂.andE₂.andE₁)
    iz (algCoords_regRep E e d Z ord.andE₁.andE₁.andE₁)).eqSymm

theorem kernel_degree_residue (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (key : Γ ⊢[PRAAx] rectKey T d one m ≐ rectKey Z d one m) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ kernelDegree E A d Z m := by
  have ie := ord.andE₂.andE₂.andE₁
  exact le_antisymm
    (kernel_degree_multiple ord a hm it iz ie (key.eqTrans (unit_multiple_key ord hm iz)))
    (kernel_degree_multiple ord a hm iz it ie (key.eqSymm.eqTrans (unit_multiple_key ord hm it)))

#print axioms unit_multiple_key
#print axioms kernel_degree_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
