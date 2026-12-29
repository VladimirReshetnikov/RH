import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionBalance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # The two actions commute with the corresponding identity sums

Both products with a representative equal the sum at its index.
The actual partner code comes from the selected chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (isEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h X L x U i r j d y : PTm n}

theorem chartHit.actionCommutes (b V : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m (keyMatrix p a m h X) ≐ j) :
    let z := fstT r
    let Y := keyPartner p a m h z X
    Γ ⊢[PRAAx] RationalCyclicAction.commutes (inst2 A X y) (actionSum sourceTag A p a m h z b V d y) d ⋏
      RationalCyclicAction.commutes (inst2 A Y y) (actionSum targetTag A p a m h z b V d y) d := by
  intro z Y
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have hq := le_trans hp.andE₁ (le_base_pw (signatureDepth_pos a m h))
  ipra_obtain ⟨hy,eq⟩ := pieceClass.targetPartner (signatureDepth a m h) hp (splitIntegrals.atIndex tab hi)
    c (keyMatrix_integral a m h X hp) (isEq_of_eq code)
  ipra_obtain ⟨bx,by'⟩ := chartHit.matchedUnits (Y := Y) hp hit hx hy code eq
  let w := actionArgs b V d y
  exact .andI
    (actionFiber.commutes hq bx act (pieceClass.sourceTranslation w hp c bx by' eq)
      (pieceClass.sourceRightTranslation w hp c bx by' eq))
    (actionFiber.commutes hq by' act (pieceClass.targetTranslation w hp c bx by' eq)
      (pieceClass.targetRightTranslation w hp c bx by' eq))

#print axioms chartHit.actionCommutes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
