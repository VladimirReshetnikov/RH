import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorTest

/-! # The order as a full ideal

The identity basis contains every integral column. The algebra unit
therefore gives a member of relative size one. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (weight_id latticeMem code_zero_of_product columns_of_factor subst_columnsIn)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integer_identity integer_regular integer_mul subst_integerRect subst_integerBasis)
open RationalMatrixAlgebra (identityMat subst_identityMat subst_matMul matMul_id_left matEq_symm)
open RationalNegacyclic (integer_standard)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D : PTm n}

theorem order_ideal (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] fullIdeal E (identityMat d) d := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have ii := integer_identity (Γ := Γ) d
  have pos := le_congr (.eqRefl one) (weight_id (Γ := Γ) d).eqSymm (le_refl one)
  refine .andI ii (.andI pos ?_)
  unfold stableLattice
  ipra_enter [hj] with [base,hd,ii,pos] using [subst_integerBasis,subst_integerRect,
    subst_weight,subst_identityMat,subst_columnsIn,subst_matMul,subst_basisAction]
  have ig := integer_mul (integer_regular base (integer_standard hj)) ii
  exact columns_of_factor ii pos hd ig ig (matMul_id_left _ _ _)

theorem order_unit (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] latticeMem (identityMat d) d e ⋏ neg (vecZero e d) ⋏
      (relativeSize E (identityMat d) d e ≐ one) := by
  have alg := ord.andE₁.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have a := order_ideal ord
  have pos := a.andE₂.andE₁
  have mem := code_zero_of_product a.andE₁ pos hd ie ie (matEq_symm (matMul_id_left e d one))
  refine ipra_and [mem,unit_live alg hd,?_]
  exact Division.quo_eq_mul (Common.pos_of_one_le pos)
    (ipra_chain [norm_unit alg base ie, ← weight_id d, ← Common.mul_one_right (weight (identityMat d) d)])

#print axioms order_ideal
#print axioms order_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
