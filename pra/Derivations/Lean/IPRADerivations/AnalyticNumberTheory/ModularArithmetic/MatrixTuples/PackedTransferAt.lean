import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFixedProducts
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCommutingTest
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchedCommutation

/-! # Intertwining on the target image suffices

The two maps are only tested on the ranges of the identity sums.
Postcomposing with the normalized target sum extends the required
identities to the full space. -/

set_option autoImplicit false
set_option maxHeartbeats 1820000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (matEq matMul subst_matEq subst_matMul)
open RationalMatrixFamilies (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h c V d y E D X L x U i r j : PTm n}

def linksTarget (A : PTm 2) (p a m h z c V d y E P Q : PTm n) :=
  let T := actionSum targetTag A p a m h z c V d y
  matEq (matMul P (matMul E T d d d) d d d) (matMul E (matMul Q T d d d) d d d) d d

ipra_subst linksTarget [subst_matEq,subst_matMul,subst_actionSum]

theorem chartHit.transferAt (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (maps : Γ ⊢[PRAAx] mapsFixedImages A p a m h (fstT r) c V d y E D)
    (test : Γ ⊢[PRAAx] linksTarget A p a m h (fstT r) c V d y E V V)
    (hx : Γ ⊢[PRAAx] lt X (keyCount p a m h))
    (code : Γ ⊢[PRAAx] localPack p (a+pieceDepth a) m m (keyMatrix p a m h X) ≐ j)
    (link : Γ ⊢[PRAAx] linksTarget A p a m h (fstT r) c V d y E (inst2 A X y)
      (inst2 A (keyPartner p a m h (fstT r) X) y)) :
    let z := fstT r
    Γ ⊢[PRAAx] transfersAction A p a m h z c V d y X (keyPartner p a m h z X)
      (forwardTransfer A p a m h z c V d y E) (backwardTransfer A p a m h z c V d y D) := by
  have pc := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have ambient := commutingTest.actionSum targetTag (fstT r) c comm
  have op := (chartHit.actionCommutes c V hp tab hi hit act hx code).andE₂
  let k := identityOrder sourceTag p a m h (fstT r) (actionArgs c V d y)
  exact .andI (transfer.intertwine k ambient test)
    (.andI (transfer.intertwine k op link) (mapsFixedImages.products hp pc maps))

#print axioms chartHit.transferAt

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
