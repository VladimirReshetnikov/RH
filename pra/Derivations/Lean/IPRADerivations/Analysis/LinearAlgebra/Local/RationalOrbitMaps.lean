import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitWidening

/-! # Forward and return programs for the two orbit grids

The outer parameter names all the box data. The inner parameter
is the word whose radix changes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnSearch (widen narrow subst_widen subst_narrow)

def widenOn (d H A : PTm 1) : PTm 2 :=
  widen (inst1 d (var 1)) (inst1 H (var 1)) (inst1 A (var 1)) (var 0)

def narrowOn (Z d H A : PTm 1) : PTm 2 :=
  narrow (inst1 Z (var 1)) (inst1 d (var 1)) (inst1 H (var 1)) (inst1 A (var 1)) (var 0)

theorem widenOn_at (d H A k : PTm 1) :
    inst2 (widenOn d H A) k (var 0) = widen d H A k := by
  simp only [inst2,widenOn,subst_widen,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

theorem narrowOn_at (Z d H A j : PTm 1) :
    inst2 (narrowOn Z d H A) j (var 0) = narrow Z d H A j := by
  simp only [inst2,narrowOn,subst_narrow,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms widenOn_at
#print axioms narrowOn_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
