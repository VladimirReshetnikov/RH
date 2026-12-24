import IPRADerivations.Analysis.LinearAlgebra.Local.RationalContractedKernelAddress

/-! # Reading the contracted class from a reference address and a twisting column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalLatticePreimage (basis subst_basis)

def kernelOutput (p q : OrderProgram) (I k : PTm 1) (J : PTm 2) (G : PTm 3) : PTm 3 :=
  let up (X : PTm 1) : PTm 3 := inst1 X (var 2)
  let d := up p.enlarged.d
  let E := up p.enlarged.E
  let D := up p.enlarged.D
  let X := presentationX E (up p.enlarged.e) d (classBasis d D (inst2 J (var 0) (var 2))) (up k)
  let R := idealKernel E (classBasis d D (var 0)) d X (up k)
  let L := multiplied E R d G
  classIndex (up q.enlarged.E) (up q.enlarged.e) (up q.d) (up q.enlarged.D)
    (basis L (up (transportMatrix q p I)) (up p.d) (up q.d))

theorem kernelOutput_at (p q : OrderProgram) (I k : PTm 1) (J : PTm 2) (G : PTm 3) (i a : PTm 1) :
    inst3 (kernelOutput p q I k J G) i a (var 0) =
      contractedAddress p q I (twistedKernel p.enlarged k i
        (inst2 J i (var 0)) (inst3 G i a (var 0))) := by
  simp only [inst3,kernelOutput,contractedAddress,contractedIdeal,twistedKernel,referenceKernel,
    subst_classIndex,subst_basis,subst_multiplied,subst_idealKernel,subst_presentationX,
    subst_classBasis,subst_inst2,subst_inst1,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,inst1_var]

#print axioms kernelOutput_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
