import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClosure
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Bounds for the lattice of multipliers at C

For an ideal containing Ce, the multipliers lie in A and
include every integral multiple of C. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_congr columnsIn subst_latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq_symm subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X Y j C : PTm n}

theorem stabilizer_inside (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hc : Γ ⊢[PRAAx] le one C)
    (h : Γ ⊢[PRAAx] stabilizes E A d T C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one)) :
    Γ ⊢[PRAAx] latticeMem A d T := by
  ipra_rcases stabilizer_multiple ord a it hc h unit as ⟨iy,my,eq⟩
  exact latticeMem_congr a.andE₁ a.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ iy it
    (matEq_symm (cancel_scale hc eq)) my

theorem stabilizer_scaled (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hc : Γ ⊢[PRAAx] le one C) :
    Γ ⊢[PRAAx] stabilizes E A d (scaleMat (natCode C) T d one) C := by
  refine (stabilizer_columns ord a (integer_scale C it) hc).iffMpr ?_
  unfold columnsIn
  ipra_enter [hj] with [ord,a,it,hc] using [subst_orderData,subst_fullIdeal,subst_integerRect,
    subst_latticeMem,subst_idealKernel,subst_scaleMat,subst_natCode,subst_colOfMat]
  have ix := integer_column a.andE₁ hj
  have mx := ideal_column ord a hj
  refine kernel_member ord a (integer_scale _ it) hc ix mx
    (integer_product ord.andE₂.andE₁ it ix) (ideal_left ord a it ix mx) ?_
  have c := ord.andE₁.andE₁
  ipra_alg_expr c

#print axioms stabilizer_inside
#print axioms stabilizer_scaled

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
