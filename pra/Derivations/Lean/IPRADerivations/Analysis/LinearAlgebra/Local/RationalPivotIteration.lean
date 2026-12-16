import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBezoutStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPrefix
import IPRADerivations.Core.RewriteTactics

/-! # Iterating adjacent Bézout reductions

The state records the pivot, the product of the column operations
and its inverse. At time i the last i columns have been cleared. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalPivotRow

open_ipra
open LeanProofs.IPRA.Foundations.SignedBezout (g subst_g)
open RationalMatrixAlgebra
open RationalRowBlocks (extend subst_extend)
open RationalRowPrefix (coeff subst_coeff)
open RationalSignedBlock (turn back subst_turn subst_back)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def pack (a X Y : PTm n) := pairT a (pairT X Y)
def pivot (s : PTm n) := fstT s
def forward (s : PTm n) := fstT (sndT s)
def backward (s : PTm n) := sndT (sndT s)

ipra_subst pack [subst_pairT]
ipra_subst pivot [subst_fstT]
ipra_subst forward [subst_fstT,subst_sndT]
ipra_subst backward [subst_sndT]

def update (W m i s : PTm n) :=
  let j := monus m (succ i)
  let b := coeff W j
  let a := pivot s
  let d := m+one
  pack (g a b)
    (matMul (forward s) (extend (turn a b) j (one+one) i) d d d)
    (matMul (extend (back a b) j (one+one) i) (backward s) d d d)

ipra_subst update [subst_pack,subst_g,subst_coeff,subst_pivot,subst_forward,subst_backward,
  subst_extend,subst_turn,subst_back,subst_matMul]

def start (m a : PTm n) := pack a (identityMat (m+one)) (identityMat (m+one))

ipra_subst start [subst_pack,subst_identityMat]

private def body : PTm 3 :=
  update (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0) (var 1)

def state (W m a i : PTm n) :=
  ap2 (rec2 (fstT (var 0)) body) i (pairT (start m a) (pairT W m))

ipra_subst state [subst_ap2,subst_pairT,subst_start]

theorem at_zero (W m a : PTm n) :
    Γ ⊢[PRAAx] state W m a zero ≐ start m a := by
  refine (rec2_zero (fstT (var 0)) body (pairT (start m a) (pairT W m))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem at_succ (W m a i : PTm n) :
    Γ ⊢[PRAAx] state W m a (succ i) ≐ update W m i (state W m a i) := by
  have h := snd_pair (Γ := Γ) (start m a) (pairT W m)
  refine (rec2_succ (fstT (var 0)) body i (pairT (start m a) (pairT W m))).eqTrans ?_
  ipra_congr (update (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [h.fstE,h.sndE,.eqRefl i,.eqRefl (state W m a i)] using [body,state,subst_update]

#print axioms at_zero
#print axioms at_succ

end LeanProofs.IPRA.Analysis.RationalPivotRow
