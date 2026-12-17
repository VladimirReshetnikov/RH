import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProgram

/-! Off the unit row, the constructed basis change is the swap of
two coordinates. Thus every other row of the positive matrix is
literally a row of the original normal matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSparseRow

open_ipra
open SpreadNeighborPivotColumns (swap subst_swap matrix matrix_at column)
open SpreadNeighborBasisChange (Basis size cell positive positive_at)
open SpreadNeighborBasisProgram (assembled target target_at)
open SpreadNeighborGenerator (position subst_position payload subst_payload inside)
open SpreadNeighborNormalMatrix (B)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborKernel (dot body_at)
open SpreadNeighborRebase (image input image_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t j k : PTm n}

export LeanProofs.IPRA.Combinatorics.IndexSwap (swap_left swap_right swap_congr twice off flip bit)

theorem matrix_off (w : PTm 2) (P J K : PTm 1) (z l : PTm n)
    (h : Γ ⊢[PRAAx] neg (t ≐ inst1 K z)) :
    Γ ⊢[PRAAx] inst2 (transpose (matrix w P J K)) l (pairT t z) ≐
      eqb (swap (inst1 J z) (inst1 K z) t) l := by
  ipra_rw [transpose_at,matrix_at]
  dsimp only [column]
  have e : Γ ⊢[PRAAx] neg (inst1 K z ≐ t) := .impI (h.wk.impE Prf.hyp0.eqSymm)
  ipra_rw [SpreadNeighborTest.test_at,eqb_of_ne e,mul_zero,add_zero,one_mul,bit]

theorem entry (v w : PTm 2) (P I K : PTm 1) (p i z l : PTm n)
    (a : Γ ⊢[PRAAx] inst1 P z ≐ p) (b : Γ ⊢[PRAAx] inst1 I z ≐ i)
    (hk : Γ ⊢[PRAAx] lt (inst1 K z) (succ i)) (ht : Γ ⊢[PRAAx] lt t (succ i))
    (h : Γ ⊢[PRAAx] neg (t ≐ inst1 K z)) :
    Γ ⊢[PRAAx] inst2 (positive (assembled v w P I K)) t (pairT l z) ≐
      inst2 (B v) (swap (position v p i z) (inst1 K z) t) (pairT l (payload p i z)) := by
  have r := target_at v a b
  refine (positive_at (assembled v w P I K) p i z t l (.andI a b)).eqTrans ?_
  refine .eqTrans ?_ (sum_delta (B v) (SpreadNeighborPivotColumns.swap_lt (inside v p i z) hk ht))
  unfold cell
  apply sum_congr_bounded
  ipra_enter [hu] with [h,r] using [subst_payload,subst_swap,subst_position,subst_inst1]
  rw [inst2_dB]
  ipra_rw [body_at,fst_pair,snd_pair]
  exact congrMul ((matrix_off w P (target v P I) K _ _ h).eqTrans
    (by ipra_rw [r] using [subst_swap])) (.eqRefl _)

#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSparseRow
