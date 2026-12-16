import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameKeyedChart

/-! # Build the row in its own residue context before any comparison -/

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

open LeanProofs.IPRA.Foundations.PackedRows (rowDecoder context)

theorem scoreInput_of_entry (ok : Δ ⊢[PRAAx] C.keyedEntry T U K N x n b j f)
    (red : Δ ⊢[PRAAx] correctResidue U.matrix (C.keyedReduction T U K N x n)
      (Syn.shift (inst1 C.motion.level T.address)) (Syn.shift (C.frameSize n T.address))) :
    Δ ⊢[PRAAx] C.scoreInput (C.keyedData T U K N x n) (C.keyedLift T U K N x n)
      (C.liftScore T U n) T.conjugation n x T.address b j f := by
  unfold keyedEntry at ok
  have size := entry_size ok
  have level : Δ ⊢[PRAAx] Syn.shift (inst1 C.motion.level T.address) ≐
      inst1 C.motion.level (pairT (var 0) (Syn.shift x)) := by
    simp only [Syn.shift,subst_inst1]
    exact ok.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂.andE₁
  refine single_of_chart ?_ ?_ ok
  · change Δ ⊢[PRAAx] (overRow (C.commonData T U K N x n)).action ≐ _
    rw [common_action]
    exact .eqRefl _
  · unfold keyedReduction at red
    exact residue_of_score (Syn.shift T.columns) (Syn.shift n) size level red

#print axioms scoreInput_of_entry

end LeanProofs.IPRA.Analysis.RationalLatticeBox.FrameLattices
