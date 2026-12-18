import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnitAddress
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitBlockReturn
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSplitUnipotentPhase

/-! # A unit direction for the Bessel phase

The first arrow of the chain survives placement into block order.
Its transposed coordinate gives a unit phase direction, even with
an empty middle block. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows

open_ipra
open SpreadSingular (tracePair unitVector subst_unitVector unit_lt)
open SpreadDualVolume (dimension upper subst_upper)
open SpreadKrylov (cut_before)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p r k f : PTm n}

def direction (p r k f : PTm n) :=
  unitVector p (upper r k*f) (inst3 blockDigits zero one (pairT zero (blockParams r k f)))

ipra_subst direction [subst_unitVector,subst_upper,subst_inst3,subst_blockParams]

theorem direction_lt (r k f : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] lt (direction p r k f) (pw p (upper r k*f)) :=
  unit_lt _ _ _ hp

private theorem first_low (k : PTm n) (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] lt (inst3 blockDigits zero one (pairT zero (blockParams r k f))) (upper r k*f) := by
  have h : Γ ⊢[PRAAx] lt (one+k) (width r k) := by ipra_le! with [hr] using [width,dimension]
  have b : Γ ⊢[PRAAx] lt (blockIndex r k zero one) (upper r k) :=
    lt_congr (index_first _ _ _ _ (le_refl one) hr).eqSymm (block_size _ _).eqSymm
      (Order.mul_add_lt_mul hr h)
  exact lt_congr (block_digit _ _ _ _ _ _).eqSymm (.eqRefl _) (Order.mul_add_lt_mul b hf)

theorem direction_phase (k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] tracePair p (dimension r k) f (chainForm p r k f)
      (Dilation.block p r k f (direction p r k f)) ≐ one := by
  have h1 : Γ ⊢[PRAAx] lt one (dimension r k) := by ipra_le! with [hr] using [dimension]
  have h0 : Γ ⊢[PRAAx] lt zero (dimension r k) := by ipra_le! using [dimension]
  refine (unit_address _ hp (block_returns r k f) hf h1 h0 (first_low k hr hf)).eqTrans
    ((Dilation.chain_value _ _ _ _ _ _ _ hp hf h1 h0).eqTrans ?_)
  have a : Γ ⊢[PRAAx] lt one (succ r) := by ipra_le! with [hr]
  have b : Γ ⊢[PRAAx] lt zero (succ r) := by ipra_le!
  have c : Γ ⊢[PRAAx] lt zero (r+r) := by ipra_le! with [hr]
  unfold fromBlock
  ipra_rw [cut_before _ _ a,cut_before _ _ b] using [subst_edge]
  exact (cut_before _ _ c).eqTrans (eqb_of_eq (.eqRefl one))

#print axioms direction_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel.Rows
