import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeFactor
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! # Testing a lattice inclusion on named columns

A map which sends every named integral column into the lattice
passes the column test on the standard vectors. Bounded search
then gives the full test, even for a nonstandard number of columns. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open ModelCompleteness (PRAModel)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_identity integer_mul)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq matMul)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat stdCol matMul_stdCol)

variable {M : PRAModel} {x : M.V} {A G d r : PTm 1}

theorem columnsIn_iff :
    columnsIn A G d r ∈ theory M x ↔
      ∀ j, lt j r ∈ theory M x → latticeMem A d (colOfMat G j d) ∈ theory M x := by
  rw [columnsIn,bounded_iff M x]
  case q => exact trivial
  simp only [subst_latticeMem,subst_colOfMat,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]

theorem factor_of_images (ia : integerRect A d d ∈ theory M x)
    (nz : le one (weight A d) ∈ theory M x) (hd : le one d ∈ theory M x)
    (ig : integerRect G d r ∈ theory M x)
    (h : ∀ V, integerRect V r one ∈ theory M x →
      latticeMem A d (matMul G V d r one) ∈ theory M x) :
    (integerRect (factorMatrix A G d r) d r ⋏
      matEq (matMul A (factorMatrix A G d r) d d r) G d r) ∈ theory M x := by
  have cols : columnsIn A G d r ∈ theory M x := by
    refine columnsIn_iff.mpr ?_
    intro j hj
    have iv : integerRect (stdCol r j) r one ∈ theory M x :=
      ipra_fact [hj] => integer_column (integer_identity r) hj
    ipra_derive [ia,nz,hd,ig,iv,hj,hit := h (stdCol r j) iv]
    exact latticeMem_congr ia nz hd (integer_mul ig iv) (integer_column ig hj)
      (matMul_stdCol G d r j hj) hit
  exact ipra_fact [ia,nz,ig,cols] => factor_of_columns ia nz ig cols

#print axioms columnsIn_iff
#print axioms factor_of_images

end LeanProofs.IPRA.Analysis.RationalCosetCode
