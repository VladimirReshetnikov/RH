import IPRADerivations.Algebra.FiniteSeries.Blocks
import IPRADerivations.Algebra.FiniteSeries.SumTranspose

/-! # Regroup a flat sum by the remainder of its index

An index has the form w*h+c. First group consecutive blocks of w
terms, then exchange h and c. No assumption on either length is
required. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def strideCell (f : PTm 2) : PTm 2 :=
  inst2 f (fstT (sndT (var 1)) * var 0 + fstT (var 1)) (sndT (sndT (var 1)))

omit [Coefficients] in
theorem stride_cell_at (f : PTm 2) (w c x h : PTm n) :
    Γ ⊢[PRAAx] inst2 (strideCell f) h (pairT c (pairT w x)) ≐ inst2 f (w*h+c) x := by
  ipra_eval [strideCell,subst_inst2]
  exact congrInst2 f (congrAdd (congrMul (snd_pair _ _).fstE (.eqRefl h)) (fst_pair _ _))
    (snd_pair _ _).sndE

theorem jet_sum_strides (f : PTm 2) (q F N w m x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetSum f q F N (w*m) x ≐ nestedSum (strideCell f) q F N w m (pairT w x) := by
  refine Prf.eqTrans ?_ (nested_transpose (strideCell f) q F N w m (pairT w x) hq).eqSymm
  refine jet_sum_blocks f (nestedBody (transposeBody (strideCell f))) q F N w m x
    (nestedData q F N w (pairT w x)) hq ?_
  ipra_enter [hh] using [subst_nestedData]
  refine Prf.eqTrans ?_ (nested_at _ _ _ _ _ _ _).eqSymm
  refine jet_sum_congr _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hc] using [subst_pairT]
  refine (inst2_offB_pair _ _ _ _).eqTrans (Prf.eqTrans ?_ (transpose_at _ _ _ _).eqSymm)
  exact (stride_cell_at _ _ _ _ _).eqSymm

#print axioms stride_cell_at
#print axioms jet_sum_strides

end LeanProofs.IPRA.Algebra.FiniteSeries
