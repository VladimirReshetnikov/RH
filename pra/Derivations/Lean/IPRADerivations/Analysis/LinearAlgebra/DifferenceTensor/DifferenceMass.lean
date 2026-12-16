import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.DifferenceVariation
import IPRADerivations.Analysis.LinearAlgebra.DifferenceTensor.SpreadRamifiedShort

/-! # Width-independent bounds for the columns of a difference tensor

Each axis contributes a factor of at most two to the absolute mass.
Individual entries have absolute value at most one, so the same
estimate controls the sum of squares. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.SpreadRamifiedTensor

open_ipra
open SpreadRamifiedArray (unpack transform subst_transform step_total block weights norm)
open SpreadRamifiedDifference (total subst_total absolute absolute_at square_at energy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stage_mass (c z f x i : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] le (total unpack (width c z f (succ i)) (stage c z f x (succ i)))
      (two*total unpack (width c z f i) (stage c z f x i)) := by
  have hK : Γ ⊢[PRAAx] le one (rows c z f i) := by ipra_pos with [hc,hz] using [rows]
  ipra_rw [incoming c z f i hi,outgoing,advance] using [subst_total]
  exact step_total _ _ _ hK

theorem stage_mass_upto (c z f x t : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (ht : Γ ⊢[PRAAx] le t f) :
    Γ ⊢[PRAAx] le (total unpack (width c z f t) (stage c z f x t))
      (pw two t*total unpack (c*pw z f) x) := by
  ipra_induct_upto t using [subst_stage,subst_total,subst_width]
  · have dim : Γ ⊢[PRAAx] width c z f zero ≐ c*pw z f := by
      unfold width
      ipra_rw [pw_zero,monus_zero]
      ipra_ring
    ipra_rw [pw_zero,dim,initial,one_mul] using [subst_total]
    exact le_refl _
  · ipra_step [ih,hi] with [hc,hz,ht] using [subst_stage,subst_total,subst_width]
    refine le_trans (stage_mass _ _ _ _ _ hc hz (lt_of_lt_of_le hi ht)) ?_
    ipra_rw [pw_succ]
    exact le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two ih)

theorem unit_total (N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] total unpack N (unitVector N j) ≐ one := by
  refine .eqTrans ?_ (impulse_mass N j hj)
  unfold total block weights
  apply sum_congr_bounded
  ipra_enter [hi]
  ipra_rw [inst2_offB_pair,zero_mul,zero_add]

theorem tensor_mass (c z f j : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] le (total unpack (c*pw (succ z) f) (tensor c z f (unitVector (c*pw z f) j)))
      (pw two f) := by
  have dim : Γ ⊢[PRAAx] width c z f f ≐ c*pw (succ z) f := by
    unfold width
    ipra_rw [monus_self,pw_zero]
    ipra_ring
  have h := stage_mass_upto c z f (unitVector (c*pw z f) j) f hc hz (le_refl _)
  ipra_rw [dim,unit_total _ _ hj,Common.mul_one_right] at h using [subst_total]
  exact h

theorem tensor_energy (c z f j : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] le (norm (c*pw (succ z) f) (tensor c z f (unitVector (c*pw z f) j)))
      (pw two f) := by
  refine le_trans ?_ (tensor_mass c z f j hc hz hj)
  unfold norm energy total
  apply sum_le_params
  ipra_enter [hi] with [hc,hz,hj] using [subst_tensor,subst_unitVector]
  rw [square_at,absolute_at]
  exact le_congr (.eqRefl _) (one_mul _) (mul_le_mul_right _ (short _ _ _ _ _ hc hz hi hj))

#print axioms tensor_mass
#print axioms tensor_energy

end LeanProofs.IPRA.Analysis.SpreadRamifiedTensor
