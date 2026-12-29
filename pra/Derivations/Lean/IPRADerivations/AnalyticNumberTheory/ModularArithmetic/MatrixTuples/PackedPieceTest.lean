import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceResidue

/-! # Matrix tests on the reduction of a retained class

Evaluate an arbitrary matrix-valued test on the coarse residue after
right multiplication by U. Codes outside the piece contribute the
zero matrix. Conjugating the input of the unshifted test therefore
gives the shifted test on the entire finite domain. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 22200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalMatrixHorner (coefficientsIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T j R : PTm n}

def pieceTerm (F J : PTm 2) (p a m d y z W T U t x j : PTm n) :=
  let i := mul p m m m (pieceResidue p a m z j) U
  condVal (pieceBit F p a m d y z W T j) (inst2 J i x) (zeroMat t t)

def pieceData (p a m d y z W T U t x : PTm n) :=
  pairT (pairT (pairT p a) (pairT m d))
    (pairT (pairT (pairT y z) (pairT W T)) (pairT U (pairT t x)))

def pieceBody (F J : PTm 2) : PTm 2 :=
  let l := fstT (var 1)
  let h := fstT (sndT (var 1))
  let r := sndT (sndT (var 1))
  pieceTerm F J (fstT (fstT l)) (sndT (fstT l)) (fstT (sndT l)) (sndT (sndT l))
    (fstT (fstT h)) (sndT (fstT h)) (fstT (sndT h)) (sndT (sndT h))
    (fstT r) (fstT (sndT r)) (sndT (sndT r)) (var 0)

ipra_subst pieceTerm [subst_condVal,subst_pieceBit,subst_inst2,subst_mul,subst_pieceResidue,subst_zeroMat]
ipra_subst pieceData

theorem pieceBody_at (F J : PTm 2) (p a m d y z W T U t x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pieceBody F J) j (pieceData p a m d y z W T U t x) ≐
      pieceTerm F J p a m d y z W T U t x j := by
  ipra_eval! [pieceBody,pieceData,subst_pieceTerm]

theorem pieceTerm_conjugate (J : PTm 2) (W T t x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] coefficientsIntegral F p d y)
    (hr : let b := shearCandidateWidth p a (a+one) m z
      Γ ⊢[PRAAx] lt R (size p b (monus m b)))
    (hj : Γ ⊢[PRAAx] lt j (size (pieceModulus p a) m m)) :
    let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
    Γ ⊢[PRAAx] pieceTerm F J p a m d y z W T (unit p m) t x l ≐
      pieceTerm F J p a m d y z W T (pieceShift p a m z R) t x j := by
  let l := conjugate (pieceModulus p a) m (pieceUnit p a m z W T R) (pieceInverse p a m z W T R) j
  have e := pieceBit_conjugate (W := W) (T := T) hp hf hr hj
  have r := mul_unit hp.andE₁ (pieceResidue_lt a m z l hp)
  unfold pieceTerm
  ipra_cases (pieceBit_cases F p a m d y z W T j) as [off,on] with [hp,hf,hr,e,r]
  · exact ipra_chain [condVal_zero (e.eqTrans off),← condVal_zero off]
  · have h := (pieceBit_iff F p a m d y z W T j).iffMp on
    have q := r.eqTrans (pieceClass.residue_forward hp hf h hr)
    exact ipra_chain [condVal_one (e.eqTrans on),congrInst2 J q (.eqRefl x),← condVal_one on]

#print axioms pieceBody_at
#print axioms pieceTerm_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
