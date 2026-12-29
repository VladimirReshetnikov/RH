import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransferCell
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartTransfers

/-! # Existence of cell transfers from a change of fixed spaces

Only the two local maps need to be supplied. Their products,
normalization and extension to all columns are derived. -/

set_option autoImplicit false
set_option maxHeartbeats 1710000
set_option maxRecDepth 28900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h c V d y E D L x U i r j : PTm n}

theorem chartHit.hasTransfer (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (maps : Γ ⊢[PRAAx] mapsFixedImages A p a m h (fstT r) c V d y E D)
    (test : Γ ⊢[PRAAx] linksTarget A p a m h (fstT r) c V d y E V V)
    (link : Γ ⊢[PRAAx] linksCell A p a m h (fstT r) j c V d y E) :
    Γ ⊢[PRAAx] hasTransfer A p a m h (fstT r) j c V d y := by
  let f := forwardTransfer A p a m h (fstT r) c V d y E
  let g := backwardTransfer A p a m h (fstT r) c V d y D
  unfold PackedRectangle.hasTransfer
  ipra_witness (pairT f g) using [subst_transfersCell,subst_fstT,subst_sndT]
  ipra_rw [fst_pair f g,snd_pair f g] using [subst_transfersCell]
  exact chartHit.transfersCell hp tab hi hit act comm maps test link

#print axioms chartHit.hasTransfer

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
