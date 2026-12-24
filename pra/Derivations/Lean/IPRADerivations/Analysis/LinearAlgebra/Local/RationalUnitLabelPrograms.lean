import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitProjection

/-! # Multiplication, action, orbit product and change on unit labels -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (TranslationTable)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.TranslationTable (read)
open RationalCyclicProduct (orbitProduct subst_orbitProduct)
open RationalMatrixAlgebra (matMul subst_matMul)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def unitTable (p : OrderProgram) (L : PTm 1) (π Z : PTm 2) : TranslationTable :=
  let z : PTm 3 := var 2
  let v := inst2 Z (var 0) z
  let w := inst2 Z (var 1) z
  ⟨L,read π p.e,inst2 π (algMul (inst1 p.E z) (inst1 p.d z) v w) z⟩

@[simp] theorem unitTable_at (p : OrderProgram) (L : PTm 1) (π Z : PTm 2) (i j : PTm 1) :
    (unitTable p L π Z).mul i j = read π (algMul p.E p.d (read Z i) (read Z j)) := by
  change Syn.subst ![i,j,var 0] (unitTable p L π Z).op = _
  simp only [unitTable,TranslationTable.read,subst_inst2,subst_algMul,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,inst1_var]

def unitAction (p : OrderProgram) (S : PTm 1) (π Z : PTm 2) : PTm 2 :=
  let z : PTm 2 := var 1
  let d := inst1 p.d z
  inst2 π (matMul (inst1 S z) (inst2 Z (var 0) z) d d one) z

@[simp] theorem unitAction_at (p : OrderProgram) (S : PTm 1) (π Z : PTm 2) (i : PTm 1) :
    read (unitAction p S π Z) i = read π (matMul S (read Z i) p.d p.d one) := by
  change Syn.subst ![i,var 0] (unitAction p S π Z) = _
  simp only [unitAction,TranslationTable.read,subst_inst2,subst_matMul,InductTactics.subst_one,
    subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

def unitNorm (p : OrderProgram) (S n : PTm 1) (π Z : PTm 2) : PTm 2 :=
  let up (Y : PTm 1) : PTm 2 := inst1 Y (var 1)
  let v : PTm 2 := inst2 Z (var 0) (var 1)
  inst2 π (orbitProduct (up p.E) (up p.e) (up S) (up p.d) v (up n)) (var 1)

@[simp] theorem unitNorm_at (p : OrderProgram) (S n : PTm 1) (π Z : PTm 2) (i : PTm 1) :
    read (unitNorm p S n π Z) i = read π (orbitProduct p.E p.e S p.d (read Z i) n) := by
  change Syn.subst ![i,var 0] (unitNorm p S n π Z) = _
  simp only [unitNorm,TranslationTable.read,subst_inst2,subst_orbitProduct,subst_inst1,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

def unitChange (p : OrderProgram) (S : PTm 1) (π Z : PTm 2) : PTm 2 :=
  let up (Y : PTm 1) : PTm 2 := inst1 Y (var 1)
  let v : PTm 2 := inst2 Z (var 0) (var 1)
  let E := up p.E
  let d := up p.d
  inst2 π (algMul E d (matMul (up S) v d d one) (unitInverse E (up p.e) d v)) (var 1)

@[simp] theorem unitChange_at (p : OrderProgram) (S : PTm 1) (π Z : PTm 2) (i : PTm 1) :
    read (unitChange p S π Z) i = read π (algMul p.E p.d (matMul S (read Z i) p.d p.d one)
      (unitInverse p.E p.e p.d (read Z i))) := by
  change Syn.subst ![i,var 0] (unitChange p S π Z) = _
  simp only [unitChange,TranslationTable.read,subst_inst2,subst_algMul,subst_matMul,
    subst_unitInverse,InductTactics.subst_one,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

#print axioms unitTable_at
#print axioms unitAction_at
#print axioms unitNorm_at
#print axioms unitChange_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
