import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerClosure

/-! # The unit in the overorder basis

The scaled unit Ce belongs to the stabilizer lattice. Its integral
coordinates in G therefore represent the unit in the basis G/C. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeCoords subst_latticeCoords product_of_code_zero)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_symm matMul)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C : PTm n}

def overUnit (G e d C : PTm n) :=
  latticeCoords G d (scaleMat (natCode C) e d one)

ipra_subst overUnit [subst_latticeCoords,subst_scaleMat,subst_natCode]

theorem over_unit (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C) :
    let G := stage E A d C d
    Γ ⊢[PRAAx] integerRect (overUnit G e d C) d one ⋏
      matEq (matMul G (overUnit G e d C) d d one) (scaleMat (natCode C) e d one) d one := by
  have f := stage_full ord a hc (le_refl d)
  have ie := ord.andE₂.andE₂.andE₁
  have h := product_of_code_zero f.andE₁ f.andE₂ (integer_scale C ie)
    (stabilizer_contains ord a hc ie)
  exact .andI h.andE₁ (matEq_symm h.andE₂)

#print axioms subst_overUnit
#print axioms over_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
