import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTracePiece
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledShear

/-! # Reading piece membership in both directions

For an integral original matrix the test on its scaled code is
exact once the scaled lattice is also preserved. For a normalized
rational matrix passing the test, integrality in the original
coordinates follows from the stored sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 22800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect wellFormedRect)
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation (modAt symmAt transfer of_integral lowerAt integral_of_bound)
open RationalSlicedFrame (inScaledFrame subst_inScaledFrame)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T K : PTm n}

def pieceScaled (p a m z K : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  inScaledFrame p a (shearCandidateB p a k m z) (shearCandidateC p a k m z)
    (shearCandidateD p a k m z) (shearCandidateU p a k m z) m b (monus m b) K

ipra_subst pieceScaled [subst_inScaledFrame,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]

theorem shearPiece.scaled (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    Γ ⊢[PRAAx] integralRect p (pieceScaled p a m z K) m m :=
  shearFibre.scaled_integral hp h.andE₂.andE₂

theorem sample_agrees_of_bit (hp : Γ ⊢[PRAAx] prime p)
    (ii : Γ ⊢[PRAAx] integralRect p (pieceScaled p a m z K) m m)
    (hit : Γ ⊢[PRAAx] pieceBit F p a m d y z W T (pieceCode p a m z K) ≐ one) :
    let s := pieceSample p a m z (pieceCode p a m z K)
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T s ⋏ modAt p (pieceDepth a) s K m m := by
  have h := ((pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit).andE₂
  exact .andI h (symmAt hp (scaledSample_at (pieceDepth a) hp h.andE₂.andE₂.andE₁.andE₁ ii))

theorem shearPiece_of_bit (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ii : Γ ⊢[PRAAx] integralRect p (pieceScaled p a m z K) m m)
    (hit : Γ ⊢[PRAAx] pieceBit F p a m d y z W T (pieceCode p a m z K) ≐ one) :
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T K := by
  ipra_obtain ⟨h,e⟩ := sample_agrees_of_bit hp ii hit
  exact shearPiece.congr hp hf h ik e

theorem shearPiece_of_normalized (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y) (wk : Γ ⊢[PRAAx] wellFormedRect K m m)
    (ii : Γ ⊢[PRAAx] integralRect p (pieceScaled p a m z K) m m)
    (hit : Γ ⊢[PRAAx] pieceBit F p a m d y z W T (pieceCode p a m z K) ≐ one) :
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T K := by
  ipra_obtain ⟨h,e⟩ := sample_agrees_of_bit hp ii hit
  have ik := integral_of_bound hp wk (transfer hp (of_integral hp h.andE₂.andE₂.andE₂.andE₁)
    (lowerAt (zero_le _) e))
  exact shearPiece.congr hp hf h ik e

#print axioms shearPiece.scaled
#print axioms sample_agrees_of_bit
#print axioms shearPiece_of_bit
#print axioms shearPiece_of_normalized

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
