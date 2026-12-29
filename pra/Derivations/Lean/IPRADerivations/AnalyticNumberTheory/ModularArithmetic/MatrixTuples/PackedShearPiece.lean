import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPolynomialMotion

/-! # Disjoint pieces of the polynomial shear test

Once a frame is selected, the two diagonal residues are determined
by K. A successful search therefore gives a unique triple of indices.
No separate invariance or corner hypothesis on K is needed because
the auxiliary matrix is a polynomial in K. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 29500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixHorner
open RationalMatrixValuation (eqAt modAt)
open RationalSlicedFrame (strongPlane)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m b r K L B C D U W T W' T' d y z z' : PTm n}

theorem polynomialFibre.of_plane (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (h : Γ ⊢[PRAAx] strongPlane p a (a+one) (scalarHorner F K m d y (succ d)) m b r B C D U) :
    Γ ⊢[PRAAx] polynomialFibre F p a m b r B C D U
      (packedBlock p (a+one) C B K m b b) (packedBlock p (a+one) U D K m r r) d y K := by
  have comm := scalarHorner_intertwines (Γ := Γ) F y (le_refl (succ d))
    (matEq_refl (matMul K K m m m) m m)
  exact shearFibre.of_commuting hp h ik (eqAt hp comm)

def inFrame (F : PTm 2) (p a m d y z W T K : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  polynomialFibre F p a m b (monus m b)
    (shearCandidateB p a k m z) (shearCandidateC p a k m z)
    (shearCandidateD p a k m z) (shearCandidateU p a k m z) W T d y K

def shearPiece (F : PTm 2) (p a m d y z W T K : PTm n) :=
  lt z (shearCandidateSize p a (a+one) m) ⋏ polynomialChoice F p a m d y K ≐ z ⋏
    inFrame F p a m d y z W T K

ipra_subst inFrame [subst_polynomialFibre,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateC,subst_shearCandidateD,subst_shearCandidateU,subst_ap2]
ipra_subst shearPiece [subst_shearCandidateSize,subst_polynomialChoice,subst_inFrame]

theorem shearPiece.of_choice (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (ok : Γ ⊢[PRAAx] lt (polynomialChoice F p a m d y K) (shearCandidateSize p a (a+one) m)) :
    let k := a+one
    let z := polynomialChoice F p a m d y K
    let b := shearCandidateWidth p a k m z
    let r := monus m b
    let W := packedBlock p k (shearCandidateC p a k m z) (shearCandidateB p a k m z) K m b b
    let T := packedBlock p k (shearCandidateU p a k m z) (shearCandidateD p a k m z) K m r r
    Γ ⊢[PRAAx] le one b ⋏ lt b m ⋏ shearPiece F p a m d y z W T K := by
  unfold polynomialChoice at ok
  have h := shearChoice_hit ok
  dsimp only [shearCandidate] at h
  ipra_obtain ⟨lo,hi,frame⟩ := h
  exact ipra_and [lo,hi,ok,.eqRefl _,polynomialFibre.of_plane hp ik frame]

theorem shearPiece.unique (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (h' : Γ ⊢[PRAAx] shearPiece F p a m d y z' W' T' K) :
    Γ ⊢[PRAAx] z ≐ z' ⋏ W ≐ W' ⋏ T ≐ T' := by
  have e := h.andE₂.andE₁.eqSymm.eqTrans h'.andE₂.andE₁
  have u := h.andE₂.andE₂
  have v := h'.andE₂.andE₂
  ipra_rw [← e] at v using [subst_inFrame]
  dsimp only [inFrame,polynomialFibre,shearFibre] at u v
  ipra_obtain ⟨_,_,_,w,t⟩ := u
  ipra_obtain ⟨_,_,_,w',t'⟩ := v
  exact ipra_and [e,w.eqSymm.eqTrans w',t.eqSymm.eqTrans t']

theorem shearPiece.transport (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] shearPiece F p a m d y z W T K)
    (v : Γ ⊢[PRAAx] inFrame F p a m d y z W T L) :
    Γ ⊢[PRAAx] shearPiece F p a m d y z W T L := by
  ipra_obtain ⟨hz,pick,u⟩ := h
  dsimp only [inFrame] at u v
  have e := polynomialFibre.choice hp hf u v (lt_congr pick.eqSymm (.eqRefl _) hz)
  exact ipra_and [hz,e.eqSymm.eqTrans pick,v]

#print axioms polynomialFibre.of_plane
#print axioms shearPiece.of_choice
#print axioms shearPiece.unique
#print axioms shearPiece.transport

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
