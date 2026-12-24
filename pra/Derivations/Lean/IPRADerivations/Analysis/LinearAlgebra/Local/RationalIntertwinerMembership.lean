import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerLattice
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeColumnPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactorBit

/-! # Testing the product of a regular representation and a rectangular matrix

Commutativity identifies the new congruence with the next column
of the product. The number of columns may differ from the degree. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border subst_border)
open RationalCosetCode (latticeMem subst_latticeMem latticeMem_congr columnsIn subst_columnsIn
  columnsIn_zero columnsIn_succ restriction_iff)
open RationalCoupled (algMul_comm)
open RationalIntegralBlocks (integerRect subst_integerRect integer_regular integer_mul)
open RationalLatticeBox (integer_column)
open RationalLocalDefect (matMul_subMat_cols)
open RationalMatrixAlgebra (matMul subst_matMul matEq_trans matEq_symm)
open RationalStarAlgebraTraceForm (regRep subst_regRep colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D W m h Z j : PTm n}

private theorem intertwiner_column (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] Fm.iff
      (latticeMem (border m d) d (matMul (regRep E d (colOfMat W j d)) Z d d one))
      (latticeMem (border m d) d (colOfMat (matMul (regRep E d Z) W d d h) j d)) := by
  have b := dilation_full ord (order_ideal ord) hm
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have base := ord.andE₂.andE₁
  have ix := integer_product base (integer_column iw hj) iz
  have iy := integer_column (integer_mul (integer_regular base iz) iw) hj
  have eq := matEq_trans (algMul_comm ord.andE₁.andE₁ (colOfMat W j d) Z)
    (matMul_subMat_cols (regRep E d Z) W d d j one h
      (le_congr (succ_eq_add_one j) (.eqRefl h) hj))
  refine .iffI ?_ ?_
  · ipra_enter [mem] with [b,hd,ix,iy,eq]
    exact latticeMem_congr b.andE₁ b.andE₂.andE₁ hd ix iy eq mem
  · ipra_enter [mem] with [b,hd,ix,iy,eq]
    exact latticeMem_congr b.andE₁ b.andE₂.andE₁ hd iy ix (matEq_symm eq) mem

private theorem intertwiner_prefix (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hj : Γ ⊢[PRAAx] le j h) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (intertwiner E W d m j) d Z)
      (columnsIn (border m d) (matMul (regRep E d Z) W d d h) d j) := by
  ipra_binduct_upto j using [subst_latticeMem,subst_intertwiner,subst_columnsIn,
    subst_border,subst_matMul,subst_regRep,Fm.iff]
  · ipra_rw [intertwiner_zero] using [subst_latticeMem,Fm.iff]
    exact .iffI (.impI (columnsIn_zero _ _ _)) (.impI (order_member ord iz).wk)
  · ipra_step [ih,hi] with [ord,iw,hm,iz,hj] using [subst_orderData,subst_integerRect,
      subst_latticeMem,subst_intertwiner,subst_columnsIn,subst_border,subst_matMul,
      subst_regRep,Fm.iff]
    have bound := lt_of_lt_of_le hi hj
    have r := intertwiner_prefix_full ord iw hm (le_of_lt bound)
    have f := integer_regular ord.andE₂.andE₁ (integer_column iw bound)
    have test := intertwiner_column ord iw hm iz bound
    ipra_rw [intertwiner_succ] using [subst_latticeMem,Fm.iff]
    exact (restriction_iff r.andE₁ r.andE₂ f hm ord.andE₂.andE₂.andE₂.andE₂ iz).iffTrans
      ((ih.iffAnd test).iffTrans (columnsIn_succ _ _ _ _).iffSymm)

theorem intertwiner_membership (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iw : Γ ⊢[PRAAx] integerRect W d h) (hm : Γ ⊢[PRAAx] le one m)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (intertwiner E W d m h) d Z)
      (columnsIn (border m d) (matMul (regRep E d Z) W d d h) d h) :=
  intertwiner_prefix ord iw hm iz (le_refl h)

#print axioms intertwiner_membership

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
