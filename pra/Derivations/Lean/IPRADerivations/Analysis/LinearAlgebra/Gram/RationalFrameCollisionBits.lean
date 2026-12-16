import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameActionBits
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitPair

/-! # Bounded comparison of two exact transformed frames -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}


open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalMetricPairing (GramFamily)

variable {C : Motion} {W : GramFamily} {P : Padding} {F : KernelFamily} {Z : Closing} {I : Family}
variable {T N x y a c p d : PTm n}

namespace OrbitMap

variable {K : PTm n}

open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open RationalOrthogonalBasis (matEqB)

def stabilizesB (U : OrbitMap n) (C : Motion) (F : KernelFamily) (N x : PTm n) : BFm n :=
  U.allowedB (inst1 C.metric x) (inst1 C.level x) (inst1 C.referenceTop x)
    (inst1 C.referenceMiddle x) (N*inst1 F.degree x) (inst1 C.dimension x)
    (inst1 C.referenceWidth x)

def collisionB (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) : BFm n :=
  let p := N*inst1 F.degree x
  let d := inst1 C.dimension x
  .and ((full Z C W P F I N x y a c).stabilizesB C F N x)
    (.and ((normal C W P F N y a c).stabilizesB C F N y)
      (matEqB (fullImage Z C W P F I N x y a c) (normalImage C W P F N y a c) (p+(d+p)) N))

theorem formula_collisionB (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding)
    (F : KernelFamily) (I : Family) (N x y a c : PTm n) :
    formula (collisionB Z C W P F I N x y a c) = collision Z C W P F I N x y a c := rfl

#print axioms formula_collisionB

end OrbitMap

end LeanProofs.IPRA.Analysis.RationalSplitColumn
