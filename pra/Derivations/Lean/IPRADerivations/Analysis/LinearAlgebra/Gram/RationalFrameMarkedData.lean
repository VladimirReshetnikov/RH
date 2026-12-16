import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameMeeting
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTopProjection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameUpperResidue
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameArrayAgreement

/-! # A common origin and the shared columns of one frame -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn.Closing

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
variable {D : PTm 2} {k l N h x y a c t : PTm n}

def fixed (Z : Closing) (P : Padding) (x y : PTm n) :=
  inst1 Z.pairing y ≐ inst1 Z.pairing x ⋏ inst1 Z.selector y ≐ inst1 Z.selector x ⋏
    inst1 P.adjugate y ≐ inst1 P.adjugate x

def row (Z : Closing) (C : Motion) (P : Padding) (F : KernelFamily) (I : Family)
    (D : PTm 2) (k N h x t : PTm n) :=
  let E := inst1 F.fieldData x
  let L := inst1 Z.pairing x
  let R := inst1 Z.upper x
  let r := N*h
  inst1 F.degree x ≐ h ⋏
    marked k N R (inst1 P.adjugate x) (inst1 P.matrix x) (linear E (inst1 C.lower x) N N h)
      (inst1 Z.selector x) (array {I with points := D} E L N h x) r (inst1 P.cutoff x) ⋏
    matEq (matSub R (inst1 Z.upper t) r r) (array I E L N h x) r r

ipra_subst fixed [subst_inst1]
ipra_subst row [subst_inst1,subst_marked,subst_linear,subst_array,subst_matEq,subst_matSub]

end LeanProofs.IPRA.Analysis.RationalSplitColumn.Closing
