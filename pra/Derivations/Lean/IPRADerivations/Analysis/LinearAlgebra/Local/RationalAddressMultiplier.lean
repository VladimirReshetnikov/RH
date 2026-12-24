import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedMultiplier

/-! # Cross multiplication of the multipliers at two class addresses -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCyclicProduct (backAction)
open RationalIntegralAdjugate (weight subst_weight)
open RationalLatticePreimage (basis subst_basis)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)

def crossMultiplier (p : OrderProgram) (S n i j : PTm 1) :=
  scaleMat (natCode (weight (actionIdeal p S n (classBasis p.d p.D i)) p.d))
    (fixedMultiplier p S n (classBasis p.d p.D j)) p.d one

def crossReader (p : OrderProgram) (S n : PTm 1) : PTm 3 :=
  let up (X : PTm 1) : PTm 3 := inst1 X (var 2)
  let d := up p.d
  let L := classBasis d (up p.D) (var 0)
  let R := classBasis d (up p.D) (var 1)
  let T := up (backAction S p.d n)
  scaleMat (natCode (weight (basis L T d d) d))
    (multiplier (up p.E) (up p.e) d (up p.D) R (basis R T d d)) d one

theorem crossReader_at (p : OrderProgram) (S n i j : PTm 1) :
    inst3 (crossReader p S n) i j (var 0) = crossMultiplier p S n i j := by
  change Syn.subst ![i,j,var 0] (crossReader p S n) = _
  simp only [crossReader,crossMultiplier,fixedMultiplier,actionIdeal,
    subst_scaleMat,subst_natCode,subst_weight,subst_basis,subst_multiplier,subst_classBasis,
    subst_inst1,InductTactics.subst_one,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

#print axioms crossReader_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
