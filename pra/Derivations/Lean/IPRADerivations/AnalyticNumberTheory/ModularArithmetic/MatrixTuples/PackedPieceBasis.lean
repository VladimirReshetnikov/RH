import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameLabel
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceAverage

/-! # An adapted residue basis for a nonempty shear piece

A single member witnesses that the chosen width is proper. The
chosen index alone fixes the basis and its inverse for all labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {p a m d y z W T j R : PTm n}

def pieceFrame (p a m z : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  horizontal p m b (localPack p one m b (shearCandidateB p a k m z))
    (localPack p one m (monus m b) (shearCandidateD p a k m z))

def pieceDual (p a m z : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  vertical p b (monus m b) m (localPack p one b m (shearCandidateC p a k m z))
    (localPack p one (monus m b) m (shearCandidateU p a k m z))

ipra_subst pieceFrame [subst_horizontal,subst_localPack,subst_shearCandidateWidth,
  subst_shearCandidateB,subst_shearCandidateD,subst_ap2]
ipra_subst pieceDual [subst_vertical,subst_localPack,subst_shearCandidateWidth,
  subst_shearCandidateC,subst_shearCandidateU,subst_ap2]

theorem pieceClass.width (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    let b := shearCandidateWidth p a (a+one) m z
    Γ ⊢[PRAAx] le one b ⋏ lt b m := by
  have pick := h.andE₂.andE₂.andE₁
  unfold polynomialChoice at pick
  have hit := shearChoice_hit (lt_congr pick.eqSymm (.eqRefl _) h.andE₂.andE₁)
  ipra_rw [pick] at hit using [subst_shearCandidate]
  exact .andI hit.andE₁ hit.andE₂.andE₁

theorem pieceClass.split (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    let b := shearCandidateWidth p a (a+one) m z
    Γ ⊢[PRAAx] m ≐ b + monus m b :=
  eq_add_of_le (le_of_lt (pieceClass.width h).andE₂)

theorem pieceClass.frame (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] basisChange p m (pieceFrame p a m z) (pieceDual p a m z) :=
  localPack_plane_basis hp (pieceClass.split h) h.andE₂.andE₂.andE₂.andE₁.andE₁

theorem pieceClass.shift (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hr : Γ ⊢[PRAAx] lt R (pieceLabelCount p a m z)) :
    let b := shearCandidateWidth p a (a+one) m z
    Γ ⊢[PRAAx] pieceShift p a m z R ≐
      conjugate p m (pieceFrame p a m z) (pieceDual p a m z) (blockShear p m b (monus m b) R) :=
  localPack_frameLabel hp (pieceClass.split h) h.andE₂.andE₂.andE₂.andE₁.andE₁ hr

#print axioms pieceClass.width
#print axioms pieceClass.split
#print axioms pieceClass.frame
#print axioms pieceClass.shift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
