import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartTransfers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignedBalance

/-! # Balancing a signed difference by two chart transfers

Both actions use the same residue classes. The transfers,
normalizations and dimensions may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 1810000
set_option maxRecDepth 28800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAverages (traceDifferenceWeights subst_traceDifferenceWeights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W A C : PTm 2}
  {p a m h L x i r w c U d y b V e v : PTm n}

theorem chartTransfers.signedBalance (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W (traceTable A) (traceTable C)
      (keyCount p a m h) w (actionArgs c U d y) (actionArgs b V e v))
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (act' : Γ ⊢[PRAAx] multiplicativeAction C (pw p (signatureDepth a m h)) m e v)
    (pos : Γ ⊢[PRAAx] chartTransfers F G B A p a m h L x i r c U d y)
    (neg : Γ ⊢[PRAAx] chartTransfers F G B C p a m h L x i r b V e v) :
    Γ ⊢[PRAAx] chartBalances F G B W p a m h L x i r w := by
  unfold chartTransfers at pos neg
  unfold chartBalances
  ipra_enter [hj,hit] with [hp,tab,hi,diff,act,act'] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_traceDifferenceWeights,subst_keyCount,subst_actionArgs,subst_multiplicativeAction,
    subst_signatureDepth,subst_size,subst_pieceModulus,subst_chartHit,subst_pieceResidue,subst_fstT,
    subst_balancedKeys,subst_ap2]
  ipra_scope j _ _ shifting [h,w]
  refine (chartHit.balance_iff W h' w' hp tab hi hit).iffMpr ?_
  exact identityBalance.subtract hp diff
    (hasTransfer.balance hp act ((pos.allOpen.wk.wk.impE hj).impE hit))
    (hasTransfer.balance hp act' ((neg.allOpen.wk.wk.impE hj).impE hit))

#print axioms chartTransfers.signedBalance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
