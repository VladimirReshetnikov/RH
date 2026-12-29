import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPiecePermutation

/-! # Reading a finite shear class modulo the prime

Conjugation at the higher precision projects to right multiplication
by the prescribed label. This holds on every retained code without
an invertibility assumption on its residue. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 22200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)
open RationalSlicedFrame (frameShear_unimodular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T j R : PTm n}

def pieceResidue (p a m z j : PTm n) :=
  localPack p one m m (pieceSample p a m z j)

def pieceShift (p a m z R : PTm n) :=
  localPack p one m m (RationalRadicalConjugacy.shear (pieceLabel p a m z R) m)

ipra_subst pieceResidue [subst_localPack,subst_pieceSample]
ipra_subst pieceShift [subst_localPack,RationalRadicalConjugacy.subst_shear,subst_pieceLabel]

theorem pieceResidue_lt (a m z j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt (pieceResidue p a m z j) (size p m m) :=
  lt_congr (.eqRefl _) (show Γ ⊢[PRAAx] size (pw p one) m m ≐ size p m m by
    ipra_rw [Common.pw_one p] using [subst_size]) (localPack_lt _ _ _ _ hp)

theorem pieceClass.shift_integral (R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j) :
    Γ ⊢[PRAAx] integralRect p (RationalRadicalConjugacy.shear (pieceLabel p a m z R) m) m m := by
  let b := shearCandidateWidth p a (a+one) m z
  exact (frameShear_unimodular hp h.andE₂.andE₂.andE₂.andE₁.andE₁
    (integral_rationalLift p b (monus m b) R hp)).andE₁

theorem pieceClass.residue_forward (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b))) :
    let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
    Γ ⊢[PRAAx] pieceResidue p a m z l ≐ mul p m m m (pieceResidue p a m z j) (pieceShift p a m z R) := by
  have e := pieceClass.forward hp hf h hr
  have is := pieceClass.shift_integral R hp h
  have ik := h.andE₂.andE₂.andE₂.andE₂.andE₁
  have il := e.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  have q := localPack_mul one hp ik is
  ipra_rw [Common.pw_one p] at q using [subst_mul]
  exact (localPack_eq_of_modAt hp il (integralRect_matMul _ _ _ _ _ _ hp ik is) e.andE₂).eqTrans q

#print axioms pieceResidue_lt
#print axioms pieceClass.shift_integral
#print axioms pieceClass.residue_forward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
