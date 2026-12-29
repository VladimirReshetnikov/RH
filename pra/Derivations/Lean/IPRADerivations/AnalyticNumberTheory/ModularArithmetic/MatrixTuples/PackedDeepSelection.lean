import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepCode
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellSelection

/-! # Stability of a selected cell under deep congruence

A successful piece test certifies the scaled frame. Pulling back
a congruence through that frame loses at most a digits. The remaining
digits determine both integrality and the tested matrix code. -/

set_option autoImplicit false
set_option maxHeartbeats 1110000
set_option maxRecDepth 23900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimeAdjacentPermutationSwap (bits_equal)
open RationalMatrixAlgebra (integralRect wellFormedRect_matMul)
open RationalMatrixValuation (modAt symmAt integral_of_bound transfer of_integral lowerAt)
open RationalSlicedFrame (frameScale_pull_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2}
  {p a m L x X i r j K H z d y W T : PTm n}

theorem deepCode.scaled_at (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H)
    (hit : Γ ⊢[PRAAx] pieceBit F p a m d y z W T j ≐ one) :
    Γ ⊢[PRAAx] RationalMatrixValuation.modAt p (a+pieceDepth a) (pieceScaled p a m z K) (pieceScaled p a m z H) m m := by
  have h := ((pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit).andE₂
  exact frameScale_pull_at hp h.andE₂.andE₂.andE₁.andE₁ (deepCode.modAt hp ik ih eq)

theorem cellSelection.transfer (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] RationalMatrixValuation.modAt p (a+pieceDepth a) (pieceScaled p a m z K) (pieceScaled p a m z H) m m)
    (on : Γ ⊢[PRAAx] cellSelection p a m z j K ≐ one) :
    Γ ⊢[PRAAx] cellSelection p a m z j H ≐ one := by
  ipra_obtain ⟨ik,code⟩ := (cellSelection_iff _ _ _ _ _ _).iffMp on
  have ih : Γ ⊢[PRAAx] integralRect p (pieceScaled p a m z H) m m :=
    integral_of_bound hp (wellFormedRect_matMul _ _ _ _ _)
      (RationalMatrixValuation.transfer hp (of_integral hp ik) (lowerAt (zero_le _) e))
  exact (cellSelection_iff _ _ _ _ _ _).iffMpr
    (.andI ih ((localPack_eq_of_modAt hp ik ih e).eqSymm.eqTrans code))

theorem deepCode.cellSelection_eq (hp : Γ ⊢[PRAAx] prime p)
    (ik : Γ ⊢[PRAAx] integralRect p K m m) (ih : Γ ⊢[PRAAx] integralRect p H m m)
    (eq : Γ ⊢[PRAAx] deepCode p a m K ≐ deepCode p a m H)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j) :
    Γ ⊢[PRAAx] cellSelection p a m (fstT r) j K ≐ cellSelection p a m (fstT r) j H := by
  have e := deepCode.scaled_at hp ik ih eq hit.andE₂.andE₂.andE₂.andE₁
  have rev := symmAt hp e
  exact bits_equal _ _ (cellSelection_cases _ _ _ _ _ _) (cellSelection_cases _ _ _ _ _ _)
    (.andI (.impI (cellSelection.transfer hp.wk e.wk Prf.hyp0))
      (.impI (cellSelection.transfer hp.wk rev.wk Prf.hyp0)))

#print axioms deepCode.scaled_at
#print axioms cellSelection.transfer
#print axioms deepCode.cellSelection_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
