import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTransferAt
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCellTransfer

/-! # Constructing the two transfers for an entire cell

Only the range of the target sum is tested for intertwining.
The same two maps work for all high representatives in the cell. -/

set_option autoImplicit false
set_option maxHeartbeats 1990000
set_option maxRecDepth 30100

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (isEq subst_isEq eq_of_isEq_one)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B A : PTm 2}
  {p a m h c V d y E D L x U i r j : PTm n}

def linksCell (A : PTm 2) (p a m h z j c V d y E : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let Z := Syn.shift z
  let Y := keyPartner P K M H Z (var 0)
  Fm.all (lt (var 0) (keyCount P K M H) ⟶
    isEq (localPack P (K+pieceDepth K) M M (keyMatrix P K M H (var 0))) (Syn.shift j) ≐ one ⟶
    linksTarget A P K M H Z (Syn.shift c) (Syn.shift V) (Syn.shift d) (Syn.shift y) (Syn.shift E)
      (inst2 A (var 0) (Syn.shift y)) (inst2 A Y (Syn.shift y)))

ipra_subst linksCell [Syn.shift_subst,Syn.subst_shift,subst_keyPartner,subst_keyCount,subst_isEq,
  subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_linksTarget,subst_inst2,subst_ap2]

theorem chartHit.transfersCell (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (hi : Γ ⊢[PRAAx] lt i L)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x U i r j)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw p (signatureDepth a m h)) m d y V)
    (maps : Γ ⊢[PRAAx] mapsFixedImages A p a m h (fstT r) c V d y E D)
    (test : Γ ⊢[PRAAx] linksTarget A p a m h (fstT r) c V d y E V V)
    (link : Γ ⊢[PRAAx] linksCell A p a m h (fstT r) j c V d y E) :
    let z := fstT r
    Γ ⊢[PRAAx] transfersCell A p a m h z j c V d y
      (forwardTransfer A p a m h z c V d y E) (backwardTransfer A p a m h z c V d y D) := by
  dsimp only [transfersCell]
  ipra_enter [hx,code] with [hp,tab,hi,hit,act,comm,maps,test,link] using [Fermat.subst_prime,
    subst_splitIntegrals,subst_chartHit,subst_multiplicativeAction,subst_commutingTest,subst_signatureDepth,
    subst_mapsFixedImages,subst_linksTarget,subst_linksCell,subst_fstT,subst_keyCount,subst_isEq,
    subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_transfersAction,subst_keyPartner,subst_ap2,
    subst_forwardTransfer,subst_backwardTransfer]
  ipra_scope X _ _
  ipra_specialize link at X as op with [hx,code] using [linksCell,subst_keyCount,subst_isEq,
    subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_linksTarget,subst_keyPartner,subst_inst2,subst_ap2]
  exact chartHit.transferAt hp tab hi hit act comm maps test hx (eq_of_isEq_one code) op

#print axioms chartHit.transfersCell

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
