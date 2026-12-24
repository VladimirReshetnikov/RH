import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedClassUnit

/-! # Reading the unit of a fixed class at its address -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (backAction orbitProduct subst_orbitProduct)
open RationalIntegralAdjugate (weight subst_weight)
open RationalLatticePreimage (basis subst_basis)

def fixedUnitReader (p : OrderProgram) (S n : PTm 1) : PTm 2 :=
  let up (X : PTm 1) := inst1 X (var 1)
  let d := up p.d
  let L := classBasis d (up p.D) (var 0)
  let A := basis L (up (backAction S p.d n)) d d
  let U := multiplier (up p.E) (up p.e) d (up p.D) L A
  divideVector (orbitProduct (up p.E) (up p.e) (up S) d U (up n)) d (pw (weight A d) (up n))

theorem fixedUnitReader_at (p : OrderProgram) (S n i : PTm 1) :
    inst2 (fixedUnitReader p S n) i (var 0) =
      fixedClassUnit p S n (classBasis p.d p.D i) := by
  change Syn.subst ![i,var 0] (fixedUnitReader p S n) = _
  simp only [fixedUnitReader,fixedClassUnit,orbitQuotientValue,fixedMultiplier,actionIdeal,
    subst_divideVector,subst_orbitProduct,subst_multiplier,subst_classBasis,subst_basis,
    subst_weight,pw,subst_ap2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,inst1_var]

#print axioms fixedUnitReader_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
