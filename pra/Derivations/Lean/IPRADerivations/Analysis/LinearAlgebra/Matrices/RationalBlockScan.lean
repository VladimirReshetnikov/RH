import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCorrection
import IPRADerivations.Foundations.GuardedTotalization

/-! # Scanning block columns for pivots

The state stores the retraction and the number of successful pivots.
If no pivot is found in the residual, retain both components. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open RationalBlockAlgebraDeterminant (firstBlockPivot subst_firstBlockPivot)
open RationalBlockTriangular (zeroMat subst_zeroMat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def step (A u v h i st : PTm n) :=
  let C := fstT st
  let Z := residual A C u v h i
  sel (eqb (firstBlockPivot Z u h) u) st
    (pairT (extend A C (selector v h i) (pivotLeft Z u h) (u*h) (v*h) h) (succ (sndT st)))

ipra_subst step [sel,subst_firstBlockPivot,subst_residual,subst_fstT,subst_sndT,
  subst_pairT,subst_extend,subst_selector,subst_pivotLeft]

private def body : PTm 3 :=
  let t := sndT (var 2)
  let a := fstT t
  let b := sndT t
  step (fstT a) (sndT a) (fstT b) (sndT b) (var 0) (var 1)

def scan (A u v h i : PTm n) :=
  ap2 (rec2 (fstT (var 0)) body) i
    (pairT (pairT (zeroMat (v*h) (u*h)) zero) (pairT (pairT A u) (pairT v h)))

ipra_subst scan [subst_ap2,subst_pairT,subst_zeroMat]

theorem scan_zero (A u v h : PTm n) :
    Γ ⊢[PRAAx] scan A u v h zero ≐ pairT (zeroMat (v*h) (u*h)) zero := by
  unfold scan
  refine (rec2_zero (fstT (var 0)) body _).eqTrans ?_
  simp only [subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  exact fst_pair _ _

theorem scan_succ (A u v h i : PTm n) :
    Γ ⊢[PRAAx] scan A u v h (succ i) ≐ step A u v h i (scan A u v h i) := by
  let init := pairT (zeroMat (v*h) (u*h)) zero
  let data := pairT (pairT A u) (pairT v h)
  have q := snd_pair (Γ := Γ) init data
  refine (rec2_succ (fstT (var 0)) body i (pairT init data)).eqTrans ?_
  ipra_congr (step (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [q.fstE.fstE,q.fstE.sndE,q.sndE.fstE,q.sndE.sndE,.eqRefl i,.eqRefl (scan A u v h i)]
    using [body,scan,init,data,subst_step]

#print axioms scan_zero
#print axioms scan_succ

end LeanProofs.IPRA.Analysis.RationalBlockRank
