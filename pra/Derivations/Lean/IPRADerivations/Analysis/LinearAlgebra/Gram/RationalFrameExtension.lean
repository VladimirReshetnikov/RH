import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMarkedPair
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitFormAgreement

/-! # Extending the three blocks of each normalized frame -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open RationalBlockRank (KernelFamily)
open RationalCosetCode (Family)
open RationalGrid (array subst_array)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMetricPairing (GramFamily)
open RationalLatticeBox (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {Z : Closing} {C : Motion} {F : KernelFamily} {P : Padding} {I : Family} {W : GramFamily}

structure FrameExtension where
  top : PTm 1
  middle : PTm 1
  gram : PTm 1

namespace FrameExtension

variable {M : FrameExtension} {N x y a c : PTm n}

def unital (L b h z : PTm n) :=
  matEq (matMul L (inject b h z) b (b*h) b) (identityMat b) b b

def common (M : FrameExtension) (C : Motion) (F : KernelFamily) (x y : PTm n) :=
  inst1 F.unit y ≐ inst1 F.unit x ⋏ inst1 C.metric y ≐ inst1 C.metric x ⋏
    inst1 M.middle y ≐ inst1 M.middle x ⋏ inst1 M.gram y ≐ inst1 M.gram x

def reads (M : FrameExtension) (Z : Closing) (C : Motion) (W : GramFamily) (P : Padding)
    (F : KernelFamily) (N x a c : PTm n) :=
  let h := inst1 F.degree x
  let r := N*h
  let d := inst1 C.dimension x
  let z := inst1 F.unit x
  let U := inst1 M.top x
  let D := inst1 M.middle x
  let R := inst1 Z.upper x
  let A := inst1 Z.middle x
  let J := linear (inst1 F.fieldData x) (inst1 C.lower x) N N h
  unital U r h z ⋏ unital D d h z ⋏
    matEq R (extend U (P.upperAfter C W F N x a c) r r N h) r r ⋏
    matEq A (extend D (P.middleAfter C W F N x a c) d d N h) d r ⋏
    matEq (form (inst1 C.metric x) R A J r d r) (inst1 M.gram x) r r

ipra_subst unital [subst_matEq,subst_matMul,subst_inject,subst_identityMat]
ipra_subst common [subst_inst1]
ipra_subst reads [subst_inst1,subst_unital,subst_matEq,subst_extend,Padding.subst_upperAfter,
  Padding.subst_middleAfter,subst_form,subst_linear]

theorem recover {L b h z R V : PTm n} (unit : Γ ⊢[PRAAx] unital L b h z)
    (read : Γ ⊢[PRAAx] matEq R (extend L V b b N h) b (N*h)) :
    Γ ⊢[PRAAx] matEq (matMul R (inject N h z) b (N*h) N) V b N :=
  matEq_trans (matMul_congr_left _ b (N*h) N read) (extend_unit V N unit)

#print axioms recover

end FrameExtension
end LeanProofs.IPRA.Analysis.RationalSplitColumn
