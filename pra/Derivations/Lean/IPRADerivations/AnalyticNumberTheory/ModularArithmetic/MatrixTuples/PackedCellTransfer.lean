import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedActionBalance

/-! # A common transfer on one residue class

The partner is computed from the source code. Its range bound
comes from packing, so there is no extra bound in the hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 26400

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (isEq subst_isEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {p a m h z j c F d y E D : PTm n}

def transfersCell (A : PTm 2) (p a m h z j c F d y E D : PTm n) :=
  let P := Syn.shift p
  let K := Syn.shift a
  let M := Syn.shift m
  let H := Syn.shift h
  let Z := Syn.shift z
  let Y := keyPartner P K M H Z (var 0)
  Fm.all (lt (var 0) (keyCount P K M H) ⟶
    isEq (localPack P (K+pieceDepth K) M M (keyMatrix P K M H (var 0))) (Syn.shift j) ≐ one ⟶
    transfersAction A P K M H Z (Syn.shift c) (Syn.shift F) (Syn.shift d) (Syn.shift y)
      (var 0) Y (Syn.shift E) (Syn.shift D))

ipra_subst transfersCell [Syn.shift_subst,Syn.subst_shift,subst_keyPartner,subst_keyCount,
  subst_isEq,subst_localPack,subst_pieceDepth,subst_keyMatrix,subst_transfersAction,subst_ap2]

theorem transfersCell.balance (hp : Γ ⊢[PRAAx] prime p)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw p (signatureDepth a m h)) m d y)
    (tr : Γ ⊢[PRAAx] transfersCell A p a m h z j c F d y E D) :
    Γ ⊢[PRAAx] identityBalance (traceTable A) p a m h z j (actionArgs c F d y) := by
  unfold transfersCell at tr
  unfold identityBalance
  ipra_enter [hx,code] with [hp,act] using [Fermat.subst_prime,subst_multiplicativeAction,
    subst_signatureDepth,subst_keyCount,subst_isEq,subst_localPack,subst_pieceDepth,subst_keyMatrix,
    subst_identityMass,subst_keyPartner,subst_actionArgs,subst_ap2]
  have t := (tr.allOpen.wk.wk.impE hx).impE code
  exact transfersAction.identityMass_eq act hx (localPack_lt _ _ _ _ hp) t

#print axioms transfersCell.balance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
