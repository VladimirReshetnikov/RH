import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetCongruence
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameListValue

/-! # Equal matrix residues give equal computed term labels -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalSplitColumn (basisLift)
open RationalSplitColumn.CosetTable (position_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X W A G J Z M q t h g j m : PTm n}

variable {Y B : PTm n}

theorem labelAt_eq (g j h : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (z : Γ ⊢[PRAAx] integerRect Z q t)
    (x : Γ ⊢[PRAAx] basisLift W A X q) (y : Γ ⊢[PRAAx] basisLift W B Y q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M) :
    Γ ⊢[PRAAx] labelAt g j Z X M q t h ≐ labelAt g j Z Y M q t h :=
  position_eq hm x y (frameTable_ready (G := readRect M q q g) (J := readRect M q (q*h) j)
    hm (.andI (readRect_integer _ _ _ _) (.andI (readRect_integer _ _ _ _) z))) e

namespace FrameLattices.ListProgram

def commonReduction (P : ListProgram) (C : FrameLattices) (i k a W A B : PTm n) :=
  let z := inst1 P.chart.address a
  let M := inst1 C.motion.level z
  let t := inst1 P.width a
  let d := C.frameSize t z
  let X := inst2 P.representative.matrix i a
  let Y := inst2 P.representative.matrix k a
  le one M ⋏ integerRect (inst1 P.chart.columns a) d t ⋏
    basisLift W A X d ⋏ basisLift W B Y d ⋏ rectKey X d d M ≐ rectKey Y d d M

theorem value_eq {P : ListProgram} {C : FrameLattices} {i k a : PTm n}
    (ok : Γ ⊢[PRAAx] P.commonReduction C i k a W A B) :
    Γ ⊢[PRAAx] inst2 (P.value C) i a ≐ inst2 (P.value C) k a := by
  unfold commonReduction at ok
  ipra_rcases ok as ⟨hm,z,x,y,e⟩
  rw [value_at,value_at]
  exact labelAt_eq _ _ _ hm z x y e

#print axioms value_eq

end FrameLattices.ListProgram

end LeanProofs.IPRA.Analysis.RationalLatticeBox
