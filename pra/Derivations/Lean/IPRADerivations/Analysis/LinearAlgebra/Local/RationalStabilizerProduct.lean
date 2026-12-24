import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalQuotientInterchange

/-! # Multiplying stabilizers with a common denominator

For a generator a of the ideal, write Ya = Ct and Xt = Cu inside
the ideal. The equality XY = CZ gives Za = Xt, hence Za = Cu. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn subst_latticeMem)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq subst_matEq matEq_trans)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C X Y Z : PTm n}

theorem stabilizer_product (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hc : Γ ⊢[PRAAx] le one C)
    (sx : Γ ⊢[PRAAx] stabilizes E A d X C) (sy : Γ ⊢[PRAAx] stabilizes E A d Y C)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode C) Z d one) d one) :
    Γ ⊢[PRAAx] stabilizes E A d Z C := by
  apply (stabilizer_columns ord a iz hc).iffMpr
  unfold columnsIn
  ipra_enter [hj] with [ord,a,ix,iy,iz,hc,sx,sy,eq] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,subst_stabilizes,subst_matEq,subst_algMul,subst_scaleMat,subst_natCode,
    subst_idealKernel,subst_latticeMem,subst_colOfMat]
  have ij := integer_column a.andE₁ hj
  have mj := ideal_column ord a hj
  ipra_rcases stabilizer_image ord a iy hc sy ij mj as ⟨it,mt,yt⟩
  ipra_rcases stabilizer_image ord a ix hc sx it mt as ⟨iu,mu,xu⟩
  have c := ord.andE₁.andE₁
  exact kernel_member ord a iz hc ij mj iu mu (matEq_trans
    (quotient_interchange c hc eq (matEq_trans (algMul_comm c _ _) yt)) xu)

#print axioms stabilizer_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
