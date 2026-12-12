import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBasisProducts

/-! The reverse kernel condition at the pivot says that the
marked pivot annihilates the pairing with the primitive row.
Divide that pairing by the pivot order to obtain the required
coordinate of a preimage under the positive normal matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivotRecovery

open_ipra
open SpreadNeighborBasisChange (Basis size inverse negative negative_at positive)
open SpreadNeighborGenerator (position subst_position inside payload subst_payload)
open SpreadNeighborNormalPivot (pivot period subst_period)
open SpreadNeighborIdeal (witness subst_witness generate)
open SpreadNeighborKernel (dot body_at subst_dot annihilates)
open SpreadNeighborMatrix (transpose transpose_at)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborRebase (image input image_at subst_input)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coordinate (H : Basis) (u : PTm 2) (p i z y : PTm n) :=
  witness (pivot H.mark p i z) (p*p) (dot H.row u i z y)

ipra_subst coordinate [subst_witness,SpreadNeighborNormalPivot.subst_pivot,subst_dot]

theorem factor (H : Basis) (u : PTm 2) (i z y j : PTm n) :
    Γ ⊢[PRAAx] dot (transpose (negative H)) u i (pairT j z) y ≐
      inst2 H.mark j z * dot H.row u i z y := by
  apply sum_scale_bounded
  ipra_enter [ht]
  ipra_rw [body_at,body_at,transpose_at,negative_at]
  ipra_ring

theorem pairing (H : Basis) (u : PTm 2) (p i z y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] annihilates (transpose (negative H)) u p i
      (pairT (position H.mark p i z) z) y) :
    Γ ⊢[PRAAx] dot H.row u i z y ≐ period H.mark p i z * coordinate H u p i z y := by
  unfold annihilates at h
  ipra_rw [factor] at h
  exact generate (Common.pos_of_two_le (two_square hp)) h

theorem row (H : Basis) (p i z t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] size H p i z) (g : Γ ⊢[PRAAx] inverse H p i z) :
    Γ ⊢[PRAAx] rem (inst2 (image (positive H) H.row) t (input i z z)) (p*p) ≐
      rem (period H.mark p i z * eqb (position H.mark p i z) t) (p*p) := by
  ipra_rw [image_at,SpreadNeighborNormalAction.flip]
  refine (SpreadNeighborBasisProducts.inverse_row H _ _ _ _ hp h g).eqTrans ?_
  ipra_rw [SpreadNeighborNormalMatrix.B_at,SpreadNeighborNormalRows.pivot_row H.mark _ _ _ _ hp]

theorem read (H : Basis) (v : PTm 2) (p i z x : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] size H p i z) (g : Γ ⊢[PRAAx] inverse H p i z) :
    Γ ⊢[PRAAx] rem (dot H.row (image (transpose (positive H)) v) i z (input i z x)) (p*p) ≐
      rem (period H.mark p i z * inst2 v (position H.mark p i z) x) (p*p) := by
  ipra_rw [SpreadNeighborAdjunction.adjoint]
  have hj := inside (Γ := Γ) H.mark p i z
  refine .eqTrans ?_ (congrAp2 remF
    ((SpreadNeighborTest.dot_at v i x (period H.mark p i z) _ zero _ hj hj).eqTrans
      (by ipra_ring)) (.eqRefl _))
  refine rem_sum_congr _ _ _ _ _ (Common.pos_of_two_le (two_square hp)) ?_
  ipra_enter [ht] with [hp,h,g] using [SpreadNeighborBasisChange.subst_size,
    SpreadNeighborBasisChange.subst_inverse,subst_position,subst_input,subst_period,
    SpreadNeighborTest.subst_data]
  ipra_rw [body_at,body_at,SpreadNeighborTest.test_at,zero_mul,add_zero]
  exact rem_mul_congr (Common.pos_of_two_le (two_square hp)) (.eqRefl _) (row H _ _ _ _ hp h g)

#print axioms pairing
#print axioms read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborPivotRecovery
