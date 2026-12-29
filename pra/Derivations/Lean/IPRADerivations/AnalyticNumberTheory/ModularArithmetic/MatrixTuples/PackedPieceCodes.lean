import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearPieceMotion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledResidue

/-! # Finite codes for a selected shear piece

The four extra blocks of a digits protect the choice of frame and
the diagonal blocks. A fifth block pays for the inverse scaling.
The representative of a member's code remains in the piece and
agrees with the member at the full precision used in the test. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 24600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m K d y z W T j : PTm n}

def pieceDepth (a : PTm n) := a+(a+(a+(a+one)))

def pieceModulus (p a : PTm n) := pw p (a+pieceDepth a)

def pieceCode (p a m z K : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  scaledResidue p a (pieceDepth a) (shearCandidateB p a k m z) (shearCandidateC p a k m z)
    (shearCandidateD p a k m z) (shearCandidateU p a k m z) m b (monus m b) K

def pieceSample (p a m z j : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  scaledSample p a (pieceDepth a) (shearCandidateB p a k m z) (shearCandidateC p a k m z)
    (shearCandidateD p a k m z) (shearCandidateU p a k m z) m b (monus m b) j

def pieceClass (F : PTm 2) (p a m d y z W T j : PTm n) :=
  lt j (size (pieceModulus p a) m m) ⋏ shearPiece F p a m d y z W T (pieceSample p a m z j)

ipra_subst pieceDepth [subst_ap2]
ipra_subst pieceModulus [subst_pieceDepth,subst_ap2]
ipra_subst pieceCode [subst_scaledResidue,subst_pieceDepth,subst_shearCandidateWidth,
  subst_shearCandidateB,subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]
ipra_subst pieceSample [subst_scaledSample,subst_pieceDepth,subst_shearCandidateWidth,
  subst_shearCandidateB,subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]
ipra_subst pieceClass [subst_size,subst_pieceModulus,subst_shearPiece,subst_pieceSample]

theorem pieceDepth_pos (a : PTm n) : Γ ⊢[PRAAx] le one (pieceDepth a) :=
  le_trans (le_trans (le_add_left one a) (le_add_left _ a))
    (le_trans (le_add_left _ a) (le_add_left _ a))

theorem pieceClass.read (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] pieceCode p a m z (pieceSample p a m z j) ≐ j :=
  scaledResidue_sample hp h.andE₂.andE₂.andE₂.andE₁.andE₁ h.andE₁

theorem shearPiece.class_of_code (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (e : Γ ⊢[PRAAx] pieceCode p a m z K ≐ j) :
    Γ ⊢[PRAAx] pieceClass F p a m d y z W T j ⋏
      modAt p (pieceDepth a) K (pieceSample p a m z j) m m := by
  ipra_rw [← e] using [subst_pieceClass,subst_modAt,subst_pieceSample]
  have u := h.andE₂.andE₂
  dsimp only [inFrame,polynomialFibre,shearFibre] at u
  ipra_obtain ⟨f,ik,c,_⟩ := u
  have ii := inScaledFrame_integral hp f.andE₁ ik c
  have E := scaledSample_at (pieceDepth a) hp f.andE₁ ii
  have il := scaledSample_integral hp ik E
  exact .andI (.andI (localPack_lt _ _ _ _ hp) (shearPiece.congr hp hf h il E)) E

#print axioms pieceDepth_pos
#print axioms pieceClass.read
#print axioms shearPiece.class_of_code

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
