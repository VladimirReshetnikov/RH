import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceCodes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScaledShear

/-! # Moving finite classes without changing their piece

The same packed basis change works for all classes in a nonempty
piece. Reading back a conjugated code has the prescribed effect
modulo p, in both directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 25600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIndependentColumns (complement subst_complement)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T j R : PTm n}

def pieceEmbed (p a m z W T R : PTm n) :=
  let k := a+one
  let b := shearCandidateWidth p a k m z
  fibreEmbed p a m b (monus m b) (shearCandidateB p a k m z) (shearCandidateU p a k m z) W T R

def pieceUnit (p a m z W T R : PTm n) :=
  localPack p (a+pieceDepth a) m m (RationalRadicalConjugacy.shear (pieceEmbed p a m z W T R) m)

def pieceInverse (p a m z W T R : PTm n) :=
  localPack p (a+pieceDepth a) m m (complement (pieceEmbed p a m z W T R) m)

ipra_subst pieceEmbed [subst_fibreEmbed,subst_shearCandidateWidth,subst_shearCandidateB,
  subst_shearCandidateU,subst_ap2]
ipra_subst pieceUnit [subst_localPack,subst_pieceDepth,RationalRadicalConjugacy.subst_shear,
  subst_pieceEmbed,subst_ap2]
ipra_subst pieceInverse [subst_localPack,subst_pieceDepth,subst_complement,subst_pieceEmbed,subst_ap2]

theorem pieceModulus_ge_two (a : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le two (pieceModulus p a) :=
  le_trans hp.andE₁ (le_base_pw (le_trans (pieceDepth_pos a) (le_add_left _ a)))

theorem pieceClass.basis (R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] basisChange (pieceModulus p a) m
      (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) :=
  localPack_basisChange hp (le_trans (pieceDepth_pos a) (le_add_left _ a))
    (shearFibre.scaled_unit R hp h.andE₂.andE₂.andE₂)

theorem pieceClass.forward (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b))) :
    let G := pieceUnit p a m z W T R
    let H := pieceInverse p a m z W T R
    let l := conjugate (pieceModulus p a) m G H j
    let S := RationalRadicalConjugacy.shear (pieceLabel p a m z R) m
    Γ ⊢[PRAAx] pieceClass F p a m d y z W T l ⋏
      modAt p one (pieceSample p a m z l) (matMul (pieceSample p a m z j) S m m m) m m := by
  have e := shearPiece.forward hp hf h.andE₂ hr
  have a₁ := shearFibre.scaled_forward (pieceDepth a) R hp
    h.andE₂.andE₂.andE₂ e.andE₁.andE₂.andE₂
  have c := shearPiece.class_of_code hp hf e.andE₁
    (a₁.eqTrans (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) (pieceClass.read hp h)) (.eqRefl _)))
  exact .andI c.andE₁ (transAt hp (symmAt hp (lowerAt (pieceDepth_pos a) c.andE₂)) e.andE₂)

theorem pieceClass.backward (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b))) :
    let G := pieceUnit p a m z W T R
    let H := pieceInverse p a m z W T R
    let l := conjugate (pieceModulus p a) m H G j
    let S := complement (pieceLabel p a m z R) m
    Γ ⊢[PRAAx] pieceClass F p a m d y z W T l ⋏
      modAt p one (pieceSample p a m z l) (matMul (pieceSample p a m z j) S m m m) m m := by
  have e := shearPiece.backward hp hf h.andE₂ hr
  have a₁ := shearFibre.scaled_backward (pieceDepth a) R hp
    h.andE₂.andE₂.andE₂ e.andE₁.andE₂.andE₂
  have c := shearPiece.class_of_code hp hf e.andE₁
    (a₁.eqTrans (mul_eq _ _ _ _ (mul_eq _ _ _ _ (.eqRefl _) (pieceClass.read hp h)) (.eqRefl _)))
  exact .andI c.andE₁ (transAt hp (symmAt hp (lowerAt (pieceDepth_pos a) c.andE₂)) e.andE₂)

#print axioms pieceModulus_ge_two
#print axioms pieceClass.basis
#print axioms pieceClass.forward
#print axioms pieceClass.backward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
