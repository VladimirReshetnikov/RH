import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitComposition
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeeting

/-! # The two normalization moves acting on the original frame -/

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

def first (C : Motion) (W : GramFamily) (N x a p d : PTm n) :=
  along (inst1 C.metric x) (inst1 C.halfForm x) (C.correction W N x a) (inst1 C.level x) p d

def second (C : Motion) (P : Padding) (F : KernelFamily) (N x c p d : PTm n) :=
  along (inst1 C.metric x) (inst1 C.halfForm x) (P.second C F N x c) (inst1 C.level x) p d

def normal (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily) (N x a c : PTm n) :=
  let p := N*inst1 F.degree x
  let d := inst1 C.dimension x
  (second C P F N x c p d).compose (first C W N x a p d) (inst1 C.level x) p d

def stabilizes (U : OrbitMap n) (C : Motion) (F : KernelFamily) (N x : PTm n) :=
  U.allowed (inst1 C.metric x) (inst1 C.level x) (inst1 C.referenceTop x) (inst1 C.referenceMiddle x)
    (N*inst1 F.degree x) (inst1 C.dimension x) (inst1 C.referenceWidth x)

def image (U : OrbitMap n) (C : Motion) (F : KernelFamily) (N x : PTm n) :=
  let p := N*inst1 F.degree x
  let d := inst1 C.dimension x
  let q := p+(d+p)
  matMul U.matrix (stack (inst1 C.upper x) (inst1 C.middle x) (inst1 C.lower x) p d N) q q N

def finish (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily) (N x a c p d : PTm n) :=
  stack (P.upperAfter C W F N x a c) (P.middleAfter C W F N x a c) (inst1 C.lower x) p d N

ipra_subst finish [subst_stack,Padding.subst_upperAfter,Padding.subst_middleAfter,subst_inst1]

def normalImage (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily) (N x a c : PTm n) :=
  (normal C W P F N x a c).image C F N x

ipra_subst normalImage [image,normal,compose,first,second,along,subst_matMul,subst_stack,
  subst_eichler,subst_inst1,Motion.subst_correction,Padding.subst_second]

def normalAllowed (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily) (N x a c : PTm n) :=
  (normal C W P F N x a c).stabilizes C F N x

ipra_subst normalAllowed [stabilizes,allowed,normal,compose,first,second,along,subst_inst1,
  subst_special,subst_metric,subst_matEq,subst_matMul,subst_stack,subst_zeroMat,subst_shear,
  subst_levelProduct,subst_matAdd,subst_eichler,subst_increment,subst_natCode,subst_scaleMat,
  subst_dual,subst_metricGram,Motion.subst_correction,Padding.subst_second]

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
