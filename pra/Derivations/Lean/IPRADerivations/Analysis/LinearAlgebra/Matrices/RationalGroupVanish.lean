import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixVanish
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGroupedCancellation

/-! # Prove vanishing on groups without choosing representatives

Test each nonzero term only at its own label. An empty group, or
one containing only zero terms, needs no certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {tag X : PTm 2} {N K s z x j k : PTm n}

def zeroOnSupport (tag X : PTm 2) (N s z x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    neg (matEq (inst2 X (var 0) (Syn.shift x)) (zeroMat (Syn.shift s) (Syn.shift s))
      (Syn.shift s) (Syn.shift s)) ⟶
    matEq (inst2 (grouped tag X) (inst2 tag (var 0) (Syn.shift z))
      (groups (Syn.shift N) (Syn.shift s) (Syn.shift z) (Syn.shift x)))
      (zeroMat (Syn.shift s) (Syn.shift s)) (Syn.shift s) (Syn.shift s))

ipra_subst zeroOnSupport [Syn.shift_subst,Syn.subst_shift,neg,subst_matEq,subst_zeroMat,subst_groups]

private theorem term_zero (h : Γ ⊢[PRAAx] zeroOnSupport tag X N s z x)
    (nz : Γ ⊢[PRAAx] neg (matEq (inst2 (grouped tag X) j (groups N s z x)) (zeroMat s s) s s))
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] matEq (inst2 (kept tag X) k (arguments j s z x)) (zeroMat s s) s s := by
  ipra_rcases eq_or_ne (inst2 tag k z) j as hit | miss with [h,nz,hk]
  · refine matEq_trans (matEq_of_eq (kept_hit X _ _ hit)) (matEq_of_double_neg ?_)
    have e := congrInst2 (grouped tag X) hit (.eqRefl (groups N s z x))
    ipra_specialize h at k as row with [hk] using [zeroOnSupport,neg,subst_matEq,subst_groups,
      subst_zeroMat,subst_inst2]
    exact .impI (nz.wk.impE (matEq_trans (matEq_of_eq e.wk.eqSymm) (row.wk.impE Prf.hyp0)))
  exact matEq_of_eq (kept_miss X _ _ miss)

theorem group_vanishes (j : PTm n) (h : Γ ⊢[PRAAx] zeroOnSupport tag X N s z x) :
    Γ ⊢[PRAAx] matEq (inst2 (grouped tag X) j (groups N s z x)) (zeroMat s s) s s := by
  apply matEq_of_double_neg
  ipra_enter [nz] with [h]
  apply nz.impE
  refine matEq_trans (matEq_of_eq (grouped_at _ _ _ _ _ _ _)) ?_
  apply sum_vanishes (F := kept tag X)
  unfold vanishes
  ipra_enter [hk] with [h,nz] using [subst_zeroOnSupport,neg,subst_matEq,subst_inst2,subst_groups,
    subst_arguments,subst_zeroMat]
  exact term_zero h nz hk

theorem groups_cancel (h : Γ ⊢[PRAAx] zeroOnSupport tag X N s z x)
    (cover : Γ ⊢[PRAAx] covers tag N K z) :
    Γ ⊢[PRAAx] matEq (matSum X N x s) (zeroMat s s) s s := by
  refine matEq_trans (matEq_symm (partition_sum X s x cover)) (sum_vanishes ?_)
  unfold vanishes
  ipra_enter [_hj] with [h] using [subst_zeroOnSupport,subst_matEq,subst_inst2,subst_groups,
    subst_zeroMat]
  exact group_vanishes _ h

#print axioms group_vanishes
#print axioms groups_cancel

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
