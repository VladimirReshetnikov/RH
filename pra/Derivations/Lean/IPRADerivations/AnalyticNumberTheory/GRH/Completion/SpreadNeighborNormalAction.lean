import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborNormalMatrix

/-! Entrywise action of the two normal matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalAction

open_ipra
open SpreadNeighborGenerator (position subst_position payload subst_payload inside)
open SpreadNeighborNormalRows (entry correction subst_correction)
open SpreadNeighborNormalMatrix
open SpreadNeighborKernel (dot body_at)
open SpreadNeighborMatrix (transpose)
open SpreadNeighborTest (test data dot_at test_at subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem flip (v w : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] dot v w i x y ≐ dot w v i y x := by
  apply sum_congr_bounded
  ipra_enter [ht]
  ipra_rw [body_at v w,body_at w v,mul_comm]

theorem first (v w : PTm 2) (p i x t y : PTm n) :
    Γ ⊢[PRAAx] dot w (transpose (A v)) i y (pairT t (payload p i x)) ≐
      inst2 v t x * inst2 w (position v p i x) y := by
  refine .eqTrans ?_ ((dot_at w i y (inst2 v t x) (position v p i x) zero (position v p i x)
    (inside v p i x) (inside v p i x)).eqTrans (by ipra_ring))
  apply sum_congr_bounded
  ipra_enter [hk] using [subst_data,subst_payload,subst_position]
  ipra_rw [body_at,body_at,A_row,test_at]
  ipra_ring

theorem second (v w : PTm 2) (p i x t y : PTm n) (ht : Γ ⊢[PRAAx] lt t (succ i)) :
    Γ ⊢[PRAAx] dot w (transpose (B v)) i y (pairT t (payload p i x)) ≐
      inst2 w t y + correction v p i x t * inst2 w (position v p i x) y := by
  refine .eqTrans ?_ ((dot_at w i y one t (correction v p i x t) (position v p i x)
    ht (inside v p i x)).eqTrans (by ipra_ring))
  apply sum_congr_bounded
  ipra_enter [hk] using [subst_data,subst_payload,subst_position,subst_correction]
  ipra_rw [body_at,body_at,B_row,test_at]
  unfold entry
  ipra_ring

theorem first_column (v w : PTm 2) (p i x k y : PTm n) :
    Γ ⊢[PRAAx] dot (A v) w i (pairT k (payload p i x)) y ≐
      eqb (position v p i x) k * dot v w i x y := by
  apply sum_scale_bounded
  ipra_enter [ht] using [subst_payload,subst_position]
  ipra_rw [body_at,body_at,A_at,axis_at,marked_at,mul_assoc]

private theorem flip_bit (a b : PTm n) : Γ ⊢[PRAAx] eqb a b ≐ eqb b a :=
  congrMonus (.eqRefl _) (add_comm _ _)

theorem second_column (v w : PTm 2) (p i x k y : PTm n) (hk : Γ ⊢[PRAAx] lt k (succ i)) :
    Γ ⊢[PRAAx] dot (B v) w i (pairT k (payload p i x)) y ≐
      inst2 w k y + eqb (position v p i x) k * dot (vector v) w i (payload p i x) y := by
  refine Prf.eqTrans ?_ (congrAdd (sum_delta w hk) (.eqRefl _))
  unfold dot
  ipra_sum_lin on (succ i) [ht] using [subst_payload,subst_position]
  rw [inst2_dB]
  ipra_rw [body_at (B v) w,body_at (vector v) w,fst_pair,snd_pair,B_at,vector_at]
  unfold entry
  ipra_rw [flip_bit (var 0) (Syn.shift k)]
  simp only [Syn.shift]
  ipra_ring

#print axioms first
#print axioms second
#print axioms first_column
#print axioms second_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborNormalAction
