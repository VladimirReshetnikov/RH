import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAddressWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalContractedKernelReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFixedMatch

/-! # Reading the contracted class from a fixed address and a unit choice -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra

def matchedOutput (p q : OrderProgram) (S n I k : PTm 1) (T : PTm 2) (W : PTm 3) : PTm 3 :=
  let E := p.enlarged
  let V := transportMatrix p p S
  let J := unitReference E V n k T
  let Z := matchedUnitReader E V n k T W
  let G := matchedColumnReader E V n J Z
  kernelOutput p q I k J G

theorem matchedOutput_at (p q : OrderProgram) (S n I k : PTm 1) (T : PTm 2) (W : PTm 3)
    (i a : PTm 1) :
    inst3 (matchedOutput p q S n I k T W) i a (var 0) =
      let E := p.enlarged
      let V := transportMatrix p p S
      let j := inst2 (unitReference E V n k T) i (var 0)
      let w := inst3 (matchedUnitReader E V n k T W) i a (var 0)
      contractedAddress p q I (twistedKernel E k i j (matchedColumn E V n i j w)) := by
  dsimp only [matchedOutput]
  rw [kernelOutput_at,matchedColumnReader_at]

#print axioms matchedOutput_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
