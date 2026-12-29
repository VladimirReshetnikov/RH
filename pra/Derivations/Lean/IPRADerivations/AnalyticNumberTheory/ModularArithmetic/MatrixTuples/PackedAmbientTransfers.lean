import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLevelExtension

/-! # All cell transfers from a common level extension

Only a chart hit calls for a second embedding. Once a frame has
been chosen, the comparison maps work for every cell in that frame. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 29800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A H : PTm 2}
  {p a m h l d y w S C V J L x U i r j : PTm n}

theorem chartHit.transfer_of_extension (b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (ext : Γ ⊢[PRAAx] levelExtension A H p a m h l d y w S C V J) :
    Γ ⊢[PRAAx] PackedRectangle.hasTransfer A p a m h (fstT r) j b V d y := by
  have c := (pieceBit_iff _ _ _ _ _ _ _ _ _ _).iffMp hit.andE₂.andE₂.andE₂.andE₁
  have choice := levelExtension.atPiece ext c
  unfold admitsFrame at choice
  ipra_obtain ⟨u,g,test⟩ := choice with [hp,tab,hi,hit,act,comm,c] using [Fermat.subst_prime,
    subst_splitIntegrals,subst_chartHit,subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,
    subst_ap2,subst_pieceClass,subst_fstT,subst_hasTransfer,subst_frameExtension]
  exact chartHit.transfer_of_equivalence hp tab hi hit act comm
    (ambientAction.fixedEquivalence (Syn.shift b) hp c u g test)

theorem chartTransfers_of_extension (r b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (ext : Γ ⊢[PRAAx] levelExtension A H p a m h l d y w S C V J) :
    Γ ⊢[PRAAx] chartTransfers F G B A p a m h L x i r b V d y := by
  unfold chartTransfers
  ipra_enter [_hj,hit] with [hp,tab,hi,act,comm,ext] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,subst_ap2,subst_levelExtension,
    subst_fstT,subst_size,subst_pieceModulus,subst_chartHit,subst_pieceResidue,subst_hasTransfer]
  exact chartHit.transfer_of_extension (Syn.shift b) hp tab hi hit act comm ext

#print axioms chartHit.transfer_of_extension
#print axioms chartTransfers_of_extension

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
