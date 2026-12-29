import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearPiece
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPolynomialCounts

/-! # Two-way motion inside a single part of the trace test

Only the part and a residue label enter the conjugating matrix.
The count identity comes from the polynomial, and the same frame
is selected after either direction of the change of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 27300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation (modAt)
open RationalRadicalConjugacy (embed subst_embed)
open RationalSlicedFrame (movedAction)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m K L W T d y z R : PTm n}

def pieceMove (p a m z W T R : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  fibreMove p a m b (monus m b) (shearCandidateB p a k m z) (shearCandidateU p a k m z) W T R

def pieceLabel (p a m z R : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  let X := rationalLift p b (monus m b) R
  embed (shearCandidateB p a k m z) (shearCandidateU p a k m z) X m b (monus m b)

ipra_subst pieceMove [subst_fibreMove,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateU,subst_ap2]
ipra_subst pieceLabel [subst_embed,subst_rationalLift,subst_shearCandidateWidth,
  subst_shearCandidateB,subst_shearCandidateU,subst_ap2]

theorem shearPiece.congr (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (il : Γ ⊢[PRAAx] integralRect p L m m)
    (e : Γ ⊢[PRAAx] modAt p (a+(a+(a+(a+one)))) K L m m) :
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T L :=
  shearPiece.transport hp hf h (polynomialFibre.congr hp h.andE₂.andE₂ hf il e)

theorem shearPiece.inverse (R : PTm n) (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K) :
    let M := pieceMove p a m z W T R
    let G := RationalRadicalConjugacy.shear M m
    let H := complement M m
    Γ ⊢[PRAAx] matEq (matMul H G m m m) (identityMat m) m m ⋏
      matEq (matMul G H m m m) (identityMat m) m m :=
  shearFibre.inverse R h.andE₂.andE₂

theorem shearPiece.forward (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b))) :
    let M := pieceMove p a m z W T R
    let Y := pieceLabel p a m z R
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T (movedAction K M m) ⋏
      modAt p one (movedAction K M m) (matMul K (RationalRadicalConjugacy.shear Y m) m m m) m m := by
  have u := h.andE₂.andE₂
  dsimp only [inFrame] at u
  have v := polynomialFibre.forward hp u (polynomialFibre.counts hp hf u) hr
  exact .andI (shearPiece.transport hp hf h v.andE₁) v.andE₂

theorem shearPiece.backward (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b))) :
    let M := pieceMove p a m z W T R
    let Y := pieceLabel p a m z R
    let L := matMul (matMul (complement M m) K m m m) (RationalRadicalConjugacy.shear M m) m m m
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T L ⋏
      modAt p one L (matMul K (complement Y m) m m m) m m := by
  have u := h.andE₂.andE₂
  dsimp only [inFrame] at u
  have v := polynomialFibre.backward hp u (polynomialFibre.counts hp hf u) hr
  exact .andI (shearPiece.transport hp hf h v.andE₁) v.andE₂

#print axioms shearPiece.congr
#print axioms shearPiece.inverse
#print axioms shearPiece.forward
#print axioms shearPiece.backward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
