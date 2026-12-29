import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPieceUnit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitTest

/-! # A Boolean test on the scaled lattice

Evaluate one record by testing its mark, preservation of the
scaled lattice, the shear piece, the power signature and
invertibility of the finite code. The last test follows from
invertibility at the original prime for any matching input. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
set_option maxRecDepth 24500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalSlicedFrame (formula_integralRectB)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i w : PTm n}

private def recordCheck (p m A mark piece s t inv : PTm n) :=
  (mark ≐ one ⋏ integralRect p A m m ⋏ piece ≐ one ⋏ s ≐ t) ⋏ inv ≐ one

ipra_subst recordCheck [subst_integralRect]

ipra_bounded recordCheck (p m A mark piece s t inv) as recordCheckB formula_recordCheckB
  using [formula_integralRectB]

private def checkTest : BFm 8 :=
  recordCheckB (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)

private def checkBit (p m A mark piece s t inv : PTm n) := bit checkTest ![p,m,A,mark,piece,s,t,inv]

ipra_subst checkBit [bit_subst]

private theorem checkBit_iff (p m A mark piece s t inv : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (checkBit p m A mark piece s t inv ≐ one)
      (recordCheck p m A mark piece s t inv) := by
  have spec := bounded_reflection (Γ := Γ) checkTest ![p,m,A,mark,piece,s,t,inv]
  rw [checkTest,formula_recordCheckB,subst_recordCheck] at spec
  exact spec

def splitBit (F G B : PTm 2) (p a m L x K i w : PTm n) :=
  let z := fstT w
  let j := pieceCode p a m z K
  let b := splitData G B p a m L x i
  checkBit p m (pieceScaled p a m z K) (splitMark G p a m L x i w)
    (pieceBit F p a m (fstT b) (fstT (sndT b)) z (fstT (sndT w)) (sndT (sndT w)) j)
    (liftedSignature p (a+pieceDepth a) (pieceDepth a) m (m+a) j) (splitKey G p a m x i)
    (frameTest (pieceModulus p a) m m j)

ipra_subst splitBit [subst_checkBit,subst_splitMark,subst_pieceScaled,subst_pieceBit,subst_pieceCode,
  subst_splitData,subst_liftedSignature,subst_pieceDepth,subst_splitKey,subst_fstT,subst_sndT,
  subst_frameTest,subst_pieceModulus]

theorem splitBit_cases (F G B : PTm 2) (p a m L x K i w : PTm n) :
    Γ ⊢[PRAAx] Bit (splitBit F G B p a m L x K i w) := by
  have test (A b c s t r : PTm n) : Γ ⊢[PRAAx] Bit (checkBit p m A b c s t r) :=
    bit_cases checkTest ![p,m,A,b,c,s,t,r]
  exact test _ _ _ _ _ _

theorem splitBit_iff (F G B : PTm 2) (p a m L x K i w : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (splitBit F G B p a m L x K i w ≐ one)
      (splitPass F G B p a m L x K i w ⋏
        frameTest (pieceModulus p a) m m (pieceCode p a m (fstT w) K) ≐ one) := by
  dsimp only [splitBit]
  exact checkBit_iff _ _ _ _ _ _ _ _

theorem splitBit_match (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m K) ≐ one) (w : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (splitBit F G B p a m L x K i w ≐ one) (splitMatch F G B p a m L x K i w) := by
  have e := splitBit_iff (Γ := Γ) F G B p a m L x K i w
  refine .andI (.impI (splitPass.matched hp.wk tab.wk hi.wk ik.wk (e.wk.iffMp .hyp0).andE₁)) ?_
  refine .impI (e.wk.iffMpr (.andI (splitMatch.pass hp.wk tab.wk hi.wk .hyp0) ?_))
  exact shearPiece.unit_of_residue hp.wk unit.wk Prf.hyp0.andE₂.andE₂

#print axioms splitBit_cases
#print axioms splitBit_iff
#print axioms splitBit_match

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
