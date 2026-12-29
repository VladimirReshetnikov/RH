import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellTransfer
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartBalances

/-! # Transfers on the selected cells of a chart

Each cell can use its own pair of matrices. Their existence
suffices, with no need to compute them uniformly across cells. -/

set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 26700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2} {p a m h z j c U d y : PTm n}

def hasTransfer (A : PTm 2) (p a m h z j c U d y : PTm n) :=
  Fm.ex (transfersCell A (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift h)
    (Syn.shift z) (Syn.shift j) (Syn.shift c) (Syn.shift U) (Syn.shift d) (Syn.shift y)
    (fstT (var 0)) (sndT (var 0)))

ipra_subst hasTransfer [Syn.shift_subst,Syn.subst_shift,subst_transfersCell,subst_fstT,subst_sndT]

theorem hasTransfer.balance (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (tr : Γ ⊢[PRAAx] hasTransfer A p a m h z j c U d y) :
    Γ ⊢[PRAAx] identityBalance (traceTable A) p a m h z j (actionArgs c U d y) := by
  unfold hasTransfer at tr
  ipra_obtain t := tr with [hp,act] using [Fermat.subst_prime,subst_multiplicativeAction,
    subst_signatureDepth,subst_identityBalance,subst_actionArgs,subst_ap2]
  exact transfersCell.balance hp act t

def chartTransfers (F G B A : PTm 2) (p a m h L x i r c U d y : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let z := fstT (Syn.shift r)
  let Y := pieceResidue P K M z (var 0)
  Fm.all (lt (var 0) (size (pieceModulus P K) M M) ⟶
    chartHit F G B P K M (Syn.shift L) (Syn.shift x) Y (Syn.shift i) (Syn.shift r) (var 0) ⟶
    hasTransfer A P K M (Syn.shift h) z (var 0) (Syn.shift c) (Syn.shift U) (Syn.shift d) (Syn.shift y))

ipra_subst chartTransfers [Syn.shift_subst,Syn.subst_shift,subst_size,subst_pieceModulus,
  subst_chartHit,subst_pieceResidue,subst_fstT,subst_hasTransfer]

#print axioms hasTransfer.balance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
