import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceTable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAdjunction

/-! Apply a contracted row to an arbitrary natural vector. The
column count need not equal the number of summands used to form
the row. In a split chart the three sizes are the integral rank,
the local rank and the number of places. -/

set_option autoImplicit false
set_option maxHeartbeats 95000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborContract

open_ipra
open SpreadNeighborKernel (body body_at)
open SpreadNeighborAdjunction (kernel kernel_at)
open SpreadNeighborLinear (contract contract_at summand_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inner (U V : PTm 2) (N x y : PTm n) := ap2 (sumF (body U V)) N (pairT x y)

def input (N y z : PTm n) := pairT N (pairT y z)

def applied (R V : PTm 2) : PTm 2 :=
  inner R V (fstT (var 1)) (pairT (var 0) (fstT (sndT (var 1)))) (sndT (sndT (var 1)))

ipra_subst inner
ipra_subst input

theorem applied_at (R V : PTm 2) (N y z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (applied R V) a (input N y z) ≐ inner R V N (pairT a y) z := by
  ipra_eval [applied,input,subst_inner]

theorem flip (U V : PTm 2) (N x y : PTm n) :
    Γ ⊢[PRAAx] inner U V N x y ≐ inner V U N y x := by
  apply sum_congr_bounded
  ipra_enter [hj]
  ipra_rw [body_at,body_at,mul_comm]

theorem by_column (W R V : PTm 2) (J x y z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB (kernel W (SpreadNeighborMatrix.transpose R) V)) j
        (pairT J (pairT x (pairT y z))) ≐
      inst2 (body (contract W R) V) j (pairT (pairT J (pairT x y)) z) := by
  ipra_rw [pB_at,body_at,contract_at,mul_comm]
  apply sum_scale_bounded
  ipra_enter [ha]
  rw [inst2_colB]
  ipra_rw [fst_pair,snd_pair]
  refine (kernel_at _ _ _ _ _ _ _ _).eqTrans (.eqTrans ?_
    (congrMul (.eqRefl _) (summand_at _ _ _ _ _ _).eqSymm))
  refine (congrMul (.eqRefl _) (congrMul (SpreadNeighborMatrix.transpose_at _ _ _ _) (.eqRefl _))).eqTrans ?_
  ipra_ring

theorem by_row (W R V : PTm 2) (N x y z a : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (kernel W (SpreadNeighborMatrix.transpose R) V)) a
        (pairT N (pairT x (pairT y z))) ≐
      inst2 (body W (applied R V)) a (pairT x (input N y z)) := by
  ipra_rw [oB_at,body_at,applied_at]
  apply sum_scale_bounded
  ipra_enter [hj]
  rw [inst2_rowB]
  ipra_rw [fst_pair,snd_pair,kernel_at,SpreadNeighborMatrix.transpose_at,body_at]

theorem contract_inner (W R V : PTm 2) (N J x y z : PTm n) :
    Γ ⊢[PRAAx] inner (contract W R) V N (pairT J (pairT x y)) z ≐
      inner W (applied R V) J x (input N y z) := by
  refine .eqTrans ?_ ((fubini (kernel W (SpreadNeighborMatrix.transpose R) V)
    J N (pairT x (pairT y z))).eqSymm.eqTrans ?_)
  · apply sum_congr_bounded
    ipra_enter [hj]
    exact (by_column _ _ _ _ _ _ _ _).eqSymm
  · apply sum_congr_bounded
    ipra_enter [ha] using [subst_input]
    exact by_row _ _ _ _ _ _ _ _

#print axioms contract_inner

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborContract
