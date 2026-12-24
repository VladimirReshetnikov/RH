import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAddressMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitHilbert90

/-! # Computing an orbit witness from a reference address and a multiplier -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalStarAlgebraTraceForm (algMul subst_algMul)

def matchedColumn (p : OrderProgram) (S n i j w : PTm 1) :=
  orbitWitness p.E p.e S p.d (crossMultiplier p S n i j)
    (algMul p.E p.d (crossMultiplier p S n j i) w) n

def matchedColumnReader (p : OrderProgram) (S n : PTm 1) (J : PTm 2) (W : PTm 3) : PTm 3 :=
  let up (X : PTm 1) : PTm 3 := inst1 X (var 2)
  let j := inst2 J (var 0) (var 2)
  let C := inst3 (crossReader p S n) (var 0) j (var 2)
  let D := inst3 (crossReader p S n) j (var 0) (var 2)
  let w := inst3 W (var 0) (var 1) (var 2)
  orbitWitness (up p.E) (up p.e) (up S) (up p.d) C (algMul (up p.E) (up p.d) D w) (up n)

theorem matchedColumnReader_at (p : OrderProgram) (S n : PTm 1) (J : PTm 2) (W : PTm 3)
    (i a : PTm 1) :
    inst3 (matchedColumnReader p S n J W) i a (var 0) =
      matchedColumn p S n i (inst2 J i (var 0)) (inst3 W i a (var 0)) := by
  change Syn.subst ![i,a,var 0] (matchedColumnReader p S n J W) = _
  simp only [matchedColumnReader,matchedColumn,subst_orbitWitness,subst_algMul,
    subst_inst3,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var,crossReader_at]

#print axioms matchedColumnReader_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
