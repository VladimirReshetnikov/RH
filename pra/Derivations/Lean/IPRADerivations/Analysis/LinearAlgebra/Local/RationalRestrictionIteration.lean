import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSingleRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCombineRestriction

/-! # Composing the row kernels by primitive recursion -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.Analysis.RationalCongruenceStack

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalLevelPrefix (nextRow subst_nextRow)
open RationalMatrixAlgebra
open RationalSingleRestriction (basis quotient left subst_basis subst_quotient subst_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def triple (S R U : PTm n) := pairT S (pairT R U)
def change (s : PTm n) := fstT s
def quotients (s : PTm n) := fstT (sndT s)
def retraction (s : PTm n) := sndT (sndT s)

ipra_subst triple [subst_pairT]
ipra_subst change [subst_fstT]
ipra_subst quotients [subst_fstT,subst_sndT]
ipra_subst retraction [subst_sndT]

def init (p : PTm n) := triple (identityMat p) (zeroMat zero p) (identityMat p)

def update (W p M k s : PTm n) :=
  let w := matMul (nextRow W k p) (change s) one p p
  let T := basis w p M
  triple (matMul (change s) T p p p)
    (stack (quotients s) T (quotient w p M) k p)
    (retract (retraction s) (left w p M) p (p+k))

ipra_subst init [subst_triple,subst_identityMat,subst_zeroMat]
ipra_subst update [subst_matMul,subst_nextRow,subst_change,subst_basis,subst_quotient,
  subst_left,subst_triple,subst_stack,subst_retract,subst_quotients,subst_retraction]

private def body : PTm 3 :=
  let t := sndT (var 2)
  update (fstT t) (fstT (sndT t)) (sndT (sndT t)) (var 0) (var 1)

def state (W p M k : PTm n) :=
  ap2 (rec2 (fstT (var 0)) body) k (pairT (init p) (triple W p M))

ipra_subst state [subst_ap2,subst_pairT,subst_init,subst_triple]

theorem at_zero (W p M : PTm n) :
    Γ ⊢[PRAAx] state W p M zero ≐ init p := by
  refine (rec2_zero (fstT (var 0)) body (pairT (init p) (triple W p M))).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem at_succ (W p M k : PTm n) :
    Γ ⊢[PRAAx] state W p M (succ k) ≐ update W p M k (state W p M k) := by
  have h := snd_pair (Γ := Γ) (init p) (pairT W (pairT p M))
  refine (rec2_succ (fstT (var 0)) body k (pairT (init p) (triple W p M))).eqTrans ?_
  ipra_congr (update (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [h.fstE,h.sndE.fstE,h.sndE.sndE,.eqRefl k,.eqRefl (state W p M k)]
    using [body,state,triple,subst_update]

#print axioms at_zero
#print axioms at_succ

end LeanProofs.IPRA.Analysis.RationalCongruenceStack
