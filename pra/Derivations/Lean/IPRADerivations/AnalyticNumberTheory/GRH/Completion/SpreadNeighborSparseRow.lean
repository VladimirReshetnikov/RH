import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProgram

/-! Off the unit row, the constructed basis change is the swap of
two coordinates. Thus every other row of the positive matrix is
literally a row of the original normal matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSparseRow

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_zero sel_one)
open SpreadNeighborPivotColumns (swap subst_swap matrix matrix_at column)
open SpreadNeighborBasisChange (Basis size cell positive positive_at)
open SpreadNeighborBasisProgram (assembled target target_at)
open SpreadNeighborGenerator (position subst_position payload subst_payload inside)
open SpreadNeighborNormalMatrix (B)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborKernel (dot body_at)
open SpreadNeighborRebase (image input image_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t j k : PTm n}

theorem swap_left (j k : PTm n) : Γ ⊢[PRAAx] swap j k j ≐ k := by
  unfold swap
  exact sel_one (eqb_of_eq (.eqRefl _))

theorem swap_right (j k : PTm n) : Γ ⊢[PRAAx] swap j k k ≐ j := by
  unfold swap
  ipra_rw [sel_one (eqb_of_eq (.eqRefl k))]
  ipra_rcases eq_or_ne k j as h | h
  · exact (sel_one (eqb_of_eq h)).eqTrans h
  · exact sel_zero (eqb_of_ne h)

theorem swap_congr (j k : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] swap j k x ≐ swap j k y := by
  ipra_rw [e] using [subst_swap]

theorem twice (j k t : PTm n) : Γ ⊢[PRAAx] swap j k (swap j k t) ≐ t := by
  ipra_rcases eq_or_ne t j as a | a
  · ipra_rw [a,swap_left,swap_right] using [subst_swap]
  ipra_rcases eq_or_ne t k as b | b with [a]
  · ipra_rw [b,swap_right,swap_left] using [subst_swap]
  have e : _ ⊢[PRAAx] swap j k t ≐ t :=
    (sel_zero (eqb_of_ne a)).eqTrans (sel_zero (eqb_of_ne b))
  exact (swap_congr j k e).eqTrans e

theorem off (j : PTm n) (h : Γ ⊢[PRAAx] neg (t ≐ k)) :
    Γ ⊢[PRAAx] neg (swap j k t ≐ j) := by
  refine .impI (h.wk.impE ?_)
  have u : (swap j k t ≐ j) :: Γ ⊢[PRAAx] swap j k t ≐ j := Prf.hyp0
  exact (twice j k t).eqSymm.eqTrans ((swap_congr j k u).eqTrans (swap_left j k))

theorem flip (j k : PTm n) {x y : PTm n} (e : Γ ⊢[PRAAx] swap j k x ≐ y) :
    Γ ⊢[PRAAx] swap j k y ≐ x := (swap_congr j k e.eqSymm).eqTrans (twice j k x)

theorem bit (j k t l : PTm n) : Γ ⊢[PRAAx] eqb (swap j k l) t ≐ eqb (swap j k t) l := by
  ipra_rcases eq_or_ne (swap j k l) t as yes | no
  · exact (eqb_of_eq yes).eqTrans (eqb_of_eq (flip j k yes)).eqSymm
  · have h : _ ⊢[PRAAx] neg (swap j k t ≐ l) :=
      .impI (no.wk.impE (flip j k Prf.hyp0))
    exact (eqb_of_ne no).eqTrans (eqb_of_ne h).eqSymm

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
