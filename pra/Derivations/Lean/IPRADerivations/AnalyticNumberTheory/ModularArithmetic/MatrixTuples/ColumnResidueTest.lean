import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadicalAverage
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceBasis
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceRows

/-! # A single translated term of the regular action test

At a retained code the two factors outside the standard radical are
fixed. At a discarded code the entire matrix test is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size subst_size
open PackedRectangle
open Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2}
  {p a m d y z W T j R : PTm n}

def residueReader : PTm 2 :=
  residueAction (fstT (var 1)) (sndT (var 1)) (var 0)

def residueLeft (p a m z j : PTm n) :=
  let N := Tuple.total p m one
  matMul (residueAction p m (pieceResidue p a m z j))
    (tupleOperator p m (frameTuple p m (pieceFrame p a m z))) N N N

def residueRight (p a m z : PTm n) :=
  frameTuple p m (pieceDual p a m z)

ipra_subst residueLeft [subst_matMul,subst_residueAction,subst_pieceResidue,subst_tupleOperator,
  subst_frameTuple,subst_pieceFrame,Tuple.subst_total]
ipra_subst residueRight [subst_frameTuple,subst_pieceDual]

theorem residueReader_at (p m Z : PTm n) :
    Γ ⊢[PRAAx] inst2 residueReader Z (pairT p m) ≐ residueAction p m Z := by
  ipra_eval [residueReader,subst_residueAction]

theorem residueTerm_miss (R : PTm n)
    (off : Γ ⊢[PRAAx] pieceBit F p a m d y z W T j ≐ zero) :
    let N := Tuple.total p m one
    Γ ⊢[PRAAx] pieceTerm F residueReader p a m d y z W T (pieceShift p a m z R)
      N (pairT p m) j ≐ zeroMat N N :=
  condVal_zero off

theorem residueTerm_hit (hp : Γ ⊢[PRAAx] prime p) (hf : Γ ⊢[PRAAx] field p m)
    (h : Γ ⊢[PRAAx] pieceClass F p a m d y z W T j)
    (hr : Γ ⊢[PRAAx] lt R (pieceLabelCount p a m z)) :
    let N := Tuple.total p m one
    let b := shearCandidateWidth p a (a+one) m z
    let U := tupleOperator p m (radicalTuple p m b R)
    let V := tupleOperator p m (residueRight p a m z)
    Γ ⊢[PRAAx] matEq (pieceTerm F residueReader p a m d y z W T (pieceShift p a m z R)
      N (pairT p m) j) (matMul (matMul (residueLeft p a m z j) U N N N) V N N N) N N := by
  have on := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMpr h
  refine matEq_trans (matEq_of_eq ((condVal_one on).eqTrans (residueReader_at _ _ _))) ?_
  ipra_rw [pieceClass.shift hp h hr] using [subst_matEq,subst_residueAction,subst_mul]
  exact residueAction_shear R hf (pieceResidue_lt a m z j hp)
    (le_of_lt (pieceClass.width h).andE₂) (pieceClass.frame hp h)

#print axioms residueReader_at
#print axioms residueTerm_miss
#print axioms residueTerm_hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
