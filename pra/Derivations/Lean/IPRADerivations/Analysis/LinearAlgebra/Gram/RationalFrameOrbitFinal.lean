import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameOrbitAction

/-! # Append the central move to the first product -/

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

def lastMove (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family)
    (N x y : PTm n) :=
  central (Z.correction C P F I N x y) (inst1 C.level x) (N*inst1 F.degree x) (inst1 C.dimension x)

def full (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  (lastMove Z C P F I N x y).compose (normal C W P F N x a c)
    (inst1 C.level x) (N*inst1 F.degree x) (inst1 C.dimension x)

def fullImage (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  (full Z C W P F I N x y a c).image C F N x

def fullAllowed (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding) (F : KernelFamily)
    (I : Family) (N x y a c : PTm n) :=
  (full Z C W P F I N x y a c).stabilizes C F N x

ipra_subst fullImage [image,full,lastMove,central,normal,compose,first,second,along,subst_matMul,
  subst_stack,subst_centre,Closing.subst_correction,subst_eichler,subst_inst1,Motion.subst_correction,
  Padding.subst_second]
ipra_subst fullAllowed [stabilizes,allowed,full,lastMove,central,normal,compose,first,second,along,
  subst_inst1,subst_special,subst_metric,subst_matEq,subst_matMul,subst_stack,subst_zeroMat,subst_shear,
  subst_levelProduct,subst_matAdd,subst_eichler,subst_increment,subst_natCode,subst_scaleMat,
  subst_dual,subst_metricGram,Motion.subst_correction,Padding.subst_second,subst_centre,
  subst_delta,Closing.subst_correction]

theorem close (m : Γ ⊢[PRAAx] C.moved W N x a)
    (r : Γ ⊢[PRAAx] P.realigned C W F T (F.multipliers N x c) N x c a)
    (meet : Γ ⊢[PRAAx] Z.meeting C W P F I N x y a c) :
    let p := N*inst1 F.degree x
    let d := inst1 C.dimension x
    Γ ⊢[PRAAx] fullAllowed Z C W P F I N x y a c ⋏
      matEq (fullImage Z C W P F I N x y a c) (finish C W P F N y a c p d) (p+(d+p)) N := by
  intro p d
  have steps := normalize m r
  refine .andI (compose_allowed (central_allowed meet.andE₁) steps.andE₁) ?_
  exact compose_action (lastMove Z C P F I N x y) (normal C W P F N x a c)
    (inst1 C.level x) p d meet.andE₂ steps.andE₂

#print axioms close

end OrbitMap
end LeanProofs.IPRA.Analysis.RationalSplitColumn
