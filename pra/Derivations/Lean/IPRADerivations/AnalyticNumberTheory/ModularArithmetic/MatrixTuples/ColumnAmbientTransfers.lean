import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAmbientTransfers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTableTransfers

/-! # Level extensions provide all transfers in a split table

The higher representation and its test stay fixed across the
entire table, independently of the list and its coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 27300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open PackedRectangle

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A H : PTm 2}
  {p a m h l d y w S C V J L x : PTm n}

theorem tableTransfers.of_extension (b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (ext : Γ ⊢[PRAAx] levelExtension A H p a m h l d y w S C V J) :
    Γ ⊢[PRAAx] tableTransfers F G B A p a m h L x b V d y := by
  unfold tableTransfers
  ipra_enter [hi] with [hp,tab,act,comm,ext] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,subst_levelExtension,
    subst_pieceLimit,subst_chartTransfers,subst_ap2]
  exact chartTransfers_of_extension _ _ hp tab (splitRow_lt hi) act comm ext

#print axioms tableTransfers.of_extension

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
