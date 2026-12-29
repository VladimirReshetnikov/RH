import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerTraceResidue
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces

/-! # Reading power traces directly from a scaled code

Undoing the scale is a change of rational basis, so the sample and
the ordinary lift of its code have exactly the same power traces.
For a member of the piece this recovers every trace residue at the
working precision without the choice of frame in the readout. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalCyclicAction (power restricted restricted_trace)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixTraceAndProjectors (matTrace matTrace_congr_matEq)
open RationalMatrixValuation (powerTraceResidue_eq_of_modAt)
open RationalPrimeDivisibility (scalarResidue subst_scalarResidue)
open RationalSignedInteger (natCode)
open RationalSlicedFrame (frameScale_inverse plane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a e t A B C D U m b r d y z W T j K : PTm n}

theorem scaledSample_powerTrace (a k j i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] plane p e t A m b r B C D U) :
    Γ ⊢[PRAAx] matTrace (power (scaledSample p a k B C D U m b r j) m i) m ≐
      matTrace (power (rationalLift (pw p (a+k)) m m j) m i) m := by
  let P := RationalSlicedFrame.frameScale (natCode (pw p a)) B C D U m b r
  let R := RationalSlicedFrame.frameScale (pInvPow p a) B C D U m b r
  let X := rationalLift (pw p (a+k)) m m j
  let Y := scaledSample p a k B C D U m b r j
  ipra_obtain ⟨pr,rp⟩ := frameScale_inverse a hp f
  have move := matMul_replace_right P m (matMul_inverse_pair_right X m rp)
  have h : Γ ⊢[PRAAx] restricted Y (identityMat m) P R X m m := ipra_and [move,rp,pr]
  exact (matTrace_congr_matEq (matMul_id_right (power Y m i) m m)).eqSymm.eqTrans
    (restricted_trace i h)

theorem pieceClass.powerTrace (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] matTrace (power (pieceSample p a m z j) m i) m ≐
      matTrace (power (rationalLift (pieceModulus p a) m m j) m i) m :=
  scaledSample_powerTrace a (pieceDepth a) j i hp h.andE₂.andE₂.andE₂.andE₁.andE₁

theorem shearPiece.powerTraceResidue (i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    let j := pieceCode p a m z K
    Γ ⊢[PRAAx] scalarResidue p (pieceDepth a) (matTrace (power K m i) m) ≐
      scalarResidue p (pieceDepth a)
        (matTrace (power (rationalLift (pieceModulus p a) m m j) m i) m) := by
  ipra_obtain ⟨c,e⟩ := shearPiece.class_of_code hp hf h (.eqRefl _)
  have ik := h.andE₂.andE₂.andE₂.andE₁
  have isample := c.andE₂.andE₂.andE₂.andE₂.andE₁
  refine (powerTraceResidue_eq_of_modAt i hp ik isample e).eqTrans ?_
  ipra_rw [pieceClass.powerTrace i hp c] using [subst_scalarResidue]

#print axioms scaledSample_powerTrace
#print axioms pieceClass.powerTrace
#print axioms shearPiece.powerTraceResidue

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
