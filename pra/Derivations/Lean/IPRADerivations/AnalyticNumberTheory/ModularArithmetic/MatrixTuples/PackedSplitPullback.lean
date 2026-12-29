import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitBit

/-! # Pulling a finite point test back to the original lattice

Each record uses its own scaled coordinates. Once the record passes,
the residue read in that chart agrees with the original matrix modulo
the prime, even if integrality in the original lattice was not given. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect wellFormedRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i w : PTm n}

def chartHit (F G B : PTm 2) (p a m L x X i w j : PTm n) :=
  let z := fstT w
  let b := splitData G B p a m L x i
  splitMark G p a m L x i w ≐ one ⋏ frameTest (pieceModulus p a) m m j ≐ one ⋏
    liftedSignature p (a+pieceDepth a) (pieceDepth a) m (m+a) j ≐ splitKey G p a m x i ⋏
    pieceBit F p a m (fstT b) (fstT (sndT b)) z (fstT (sndT w)) (sndT (sndT w)) j ≐ one ⋏
    pieceResidue p a m z j ≐ X

ipra_subst chartHit [subst_splitMark,subst_frameTest,subst_pieceModulus,subst_liftedSignature,
  subst_pieceDepth,subst_splitKey,subst_pieceBit,subst_splitData,subst_pieceResidue,subst_fstT,subst_sndT]

theorem splitPass.residue (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hk : Γ ⊢[PRAAx] wellFormedRect K m m)
    (h : Γ ⊢[PRAAx] splitPass F G B p a m L x K i w) :
    Γ ⊢[PRAAx] pieceResidue p a m (fstT w) (pieceCode p a m (fstT w) K) ≐ localPack p one m m K := by
  have ik := splitPass.integral hp tab hi hk h
  have piece := (splitPass.matched hp tab hi ik h).andE₂.andE₂
  exact (shearPiece.selected hp (splitIntegrals.atIndex tab hi) piece).andE₂.andE₁

theorem chartHit_iff (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hk : Γ ⊢[PRAAx] wellFormedRect K m m) (X w : PTm n) :
    Γ ⊢[PRAAx] Fm.iff
      (integralRect p (pieceScaled p a m (fstT w) K) m m ⋏
        chartHit F G B p a m L x X i w (pieceCode p a m (fstT w) K))
      (splitBit F G B p a m L x K i w ≐ one ⋏ localPack p one m m K ≐ X) := by
  have e := splitBit_iff (Γ := Γ) F G B p a m L x K i w
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,tab,hi,hk,e]
    ipra_obtain ⟨scaled,mark,unit,key,hit,r⟩ := h
    have pass : _ ⊢[PRAAx] splitPass F G B p a m L x K i w := ipra_and [mark,scaled,hit,key]
    have eq := splitPass.residue hp tab hi hk pass
    exact .andI (e.iffMpr (.andI pass unit)) (eq.eqSymm.eqTrans r)
  ipra_enter [h] with [hp,tab,hi,hk,e]
  ipra_obtain ⟨pass,unit⟩ := e.iffMp h.andE₁
  have r := (splitPass.residue hp tab hi hk pass).eqTrans h.andE₂
  ipra_obtain ⟨mark,scaled,hit,key⟩ := pass
  exact ipra_and [scaled,mark,unit,key,hit,r]

#print axioms splitPass.residue
#print axioms chartHit_iff

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
