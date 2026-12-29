import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitPartition

/-! # Covering matrices outside the enumerated family

A row can stand for many inputs. To count a new unit exactly once,
it suffices to match the signature of a listed row and pass the
selected polynomial test on the new matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect)
open LeanProofs.IPRA.Analysis.RationalMatrixValuation (traceSignature)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K i : PTm n}

theorem splitCount_of_key (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (hi : Γ ⊢[PRAAx] lt i L) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (unit : Γ ⊢[PRAAx] frameTest p m m (localPack p one m m K) ≐ one)
    (key : Γ ⊢[PRAAx] splitKey G p a m x i ≐ traceSignature p (pieceDepth a) m (m+a) K)
    (ok : let b := splitData G B p a m L x i
      Γ ⊢[PRAAx] lt (polynomialChoice F p a m (fstT b) (fstT (sndT b)) K)
        (shearCandidateSize p a (a+one) m)) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ one := by
  ipra_obtain ⟨hj,eq,fix⟩ := splitOwner_spec G p a m x hi
  exact splitCovered.count hp tab unit (splitCovered.of_piece hp hj fix (eq.eqTrans key)
    (shearPiece.of_choice hp ik ok).andE₂.andE₂)

#print axioms splitCount_of_key

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
