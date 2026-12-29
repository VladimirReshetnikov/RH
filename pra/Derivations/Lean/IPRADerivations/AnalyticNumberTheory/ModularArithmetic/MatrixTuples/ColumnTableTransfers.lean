import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSignedTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnTableBalances

/-! # Transfer matrices for a table of split charts

It suffices to supply one transfer for each selected cell of
each chart, independently for the two actions. -/

set_option autoImplicit false
set_option maxHeartbeats 1660000
set_option maxRecDepth 26800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open PackedRectangle
open LeanProofs.IPRA.Analysis.RationalMatrixAverages (traceDifferenceWeights subst_traceDifferenceWeights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W A C : PTm 2}
  {p a m h L x w c U d y b V e v : PTm n}

def tableTransfers (F G B A : PTm 2) (p a m h L x c U d y : PTm n) :=
  let k := pieceLimit (Syn.shift p) (Syn.shift a) (Syn.shift m)
  Fm.all (lt (var 0) (Syn.shift L * k) ⟶
    chartTransfers F G B A (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
      (Syn.shift L) (Syn.shift x) (quo (var 0) k) (rem (var 0) k)
      (Syn.shift c) (Syn.shift U) (Syn.shift d) (Syn.shift y))

ipra_subst tableTransfers [Syn.shift_subst,Syn.subst_shift,subst_pieceLimit,subst_chartTransfers,
  subst_ap2]

theorem tableTransfers.signedBalance (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (diff : Γ ⊢[PRAAx] traceDifferenceWeights W (traceTable A) (traceTable C)
      (keyCount p a m h) w (actionArgs c U d y) (actionArgs b V e v))
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (act' : Γ ⊢[PRAAx] multiplicativeAction C (pw p (signatureDepth a m h)) m e v)
    (pos : Γ ⊢[PRAAx] tableTransfers F G B A p a m h L x c U d y)
    (neg : Γ ⊢[PRAAx] tableTransfers F G B C p a m h L x b V e v) :
    Γ ⊢[PRAAx] tableBalances F G B W p a m h L x w := by
  unfold tableBalances
  ipra_enter [hi] with [hp,tab,diff,act,act'] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_traceDifferenceWeights,subst_keyCount,subst_actionArgs,subst_multiplicativeAction,
    subst_signatureDepth,subst_pieceLimit,subst_chartBalances,subst_ap2]
  exact chartTransfers.signedBalance hp tab (splitRow_lt hi) diff act act'
    (pos.allOpen.wk.impE hi) (neg.allOpen.wk.impE hi)

#print axioms tableTransfers.signedBalance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
