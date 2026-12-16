import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkCodes
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetSelection

/-! # Recover the positive level and integral columns at the address of a chart -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices

open_ipra
open RationalSplitColumn.FrameChoice (Data Lift comparison)
open RationalSplitColumn

variable {q : ℕ} {Γ : List (Fm PTm q)} {C : FrameLattices} {K : PTm 2}
variable {N i k x G b n j f : PTm q}

open LeanProofs.IPRA.Foundations.BoundedSyntax (holdSecond onRows onRows_compare)
open FrameChoice (Ballot geometry ballotAt)


variable {D : Data q} {X Y : Lift q} {z a c r J : PTm q}
open FrameChoice (definite admissible reference)

open OrbitMap (coordinateData coordinateAction)
open FrameChoice (Representative imageChecks admissible_of_image)

variable {R : Coordinates q} {V : Representative q}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
variable {T : Chart q} {U : Representative (q+1)} {Δ : List (Fm PTm (q+1))}

open RationalIntegralBlocks (integerRect subst_integerRect)
variable {g u m : PTm q}

theorem entry_reference (ok : Δ ⊢[PRAAx] C.keyedEntry T U K N x n b j f) :
    let z := Syn.shift T.address
    let w := C.frameSize (Syn.shift n) z
    Δ ⊢[PRAAx] le one (inst1 C.motion.level z) ⋏
      integerRect (Syn.shift T.columns) w (Syn.shift n) := by
  unfold keyedEntry chartEntry at ok
  ipra_rcases ok as ⟨_,_,same,_,level,_,ref,_⟩
  have size := frameSize_shared (Syn.shift n) (C := C) (x := pairT (var 0) (Syn.shift x))
    (z := Syn.shift T.address) same
  intro z w
  refine .andI ?_ ?_
  · have e := same.andE₂.andE₂.andE₂.andE₁
    exact le_congr (.eqRefl _) e.eqSymm (by ipra_le! with [level])
  · unfold w z
    ipra_rw [size] using [subst_integerRect]
    exact ref.andE₁

#print axioms entry_reference

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
