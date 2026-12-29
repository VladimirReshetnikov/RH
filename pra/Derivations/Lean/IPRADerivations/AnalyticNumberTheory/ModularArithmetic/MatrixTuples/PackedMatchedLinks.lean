import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedUnitLinks
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransferCell

/-! # A single intertwiner for all the selected cells of a frame

Matching units suffice. The opposite unit is read from the
chart, and the target sum supplies the fixed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 1780000
set_option maxRecDepth 28600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (subst_isEq eq_of_isEq_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h b V d y E L x U i r j : PTm n}

theorem chartHit.linksCell (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (link : Γ ⊢[PRAAx] linksUnits A p a m h (fstT r) b V d y E) :
    Γ ⊢[PRAAx] linksCell A p a m h (fstT r) j b V d y E := by
  unfold PackedRectangle.linksCell
  ipra_enter [hx,code] with [hp,tab,hi,hit,act,link] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_chartHit,subst_multiplicativeAction,subst_linksUnits,subst_fstT,subst_keyCount,subst_isEq,
    subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_linksTarget,subst_keyPartner,subst_inst2,
    subst_signatureDepth,subst_ap2]
  ipra_scope X _ _ shifting [p,a,m,h,r]
  let Y := keyPartner p' a' m' h' (fstT r') X
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  ipra_obtain ⟨hy,eq⟩ := pieceClass.targetPartner (signatureDepth a' m' h') hp
    (splitIntegrals.atIndex tab hi) c (keyMatrix_integral a' m' h' X hp) code
  ipra_obtain ⟨bx,by'⟩ := chartHit.matchedUnits (Y := Y) hp hit hx hy (eq_of_isEq_one code) eq
  exact linksFixed.onTarget hp c act (linksUnits.atPair link bx by' eq)

#print axioms chartHit.linksCell

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
