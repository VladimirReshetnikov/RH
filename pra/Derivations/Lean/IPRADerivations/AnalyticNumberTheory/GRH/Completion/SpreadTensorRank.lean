import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadTensorMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedLinear

/-! Injectivity of the ramified tensor over the Gaussian rationals.
The integer energy inequality is applied twice after clearing a
single common denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowElimination (nullRows null_at subst_nullRows)
open GaussianRationalRankNullityCriterion (rank rank_bound zeroVector zero_nonzero_absurd)
open GaussianRationalHorner (qzero)
open GaussianTranslatedNonconstant (recode)
open GaussianRootAlgebra (equal_of_values re_zero im_zero)
open SpreadRamifiedTensor (tensor subst_tensor expand_at)
open SpreadTensorInjective (vanishes kernel)
open SpreadGaussianScale (numerator zero_of_numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem component_image (imag : Bool) (c z f x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] nullRows (matrix c z f) (c*pw (succ z) f) (c*pw z f) x) :
    Γ ⊢[PRAAx] vanishes (c*pw (succ z) f) (tensor c z f (signed imag (c*pw z f) x)) := by
  unfold vanishes
  ipra_enter [hi] with [hc,hz,h] using [subst_tensor,subst_matrix,subst_signed,subst_nullRows]
  apply ZT.derive
  rw [← expand_at _ _ _ _ _ hc hz hi,dot_zero imag _ _ _ _ _ hi (null_at _ _ _ _ _ h hi)]
  simp

theorem kernel_at (c z f x j : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] nullRows (matrix c z f) (c*pw (succ z) f) (c*pw z f) x)
    (hj : Γ ⊢[PRAAx] lt j (c*pw z f)) :
    Γ ⊢[PRAAx] recode (LeanProofs.IPRA.Foundations.MasterCertificate.entry x j) ≐ qzero := by
  have zero_part (imag : Bool) : ZT.toZ Γ (part imag (numerator (c*pw z f) x j)) = 0 := by
    rw [← signed_at imag _ _ _ hj, ZT.toZ_eq (kernel c z f _ j hc hz
      (component_image imag c z f x hc hz h) hj)]
    simp
  apply zero_of_numerator _ _ _ hj
  apply equal_of_values
  · rw [re_zero]
    exact zero_part false
  · rw [im_zero]
    exact zero_part true

theorem trivial_kernel (c z f x : PTm n)
    (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z)
    (h : Γ ⊢[PRAAx] nullRows (matrix c z f) (c*pw (succ z) f) (c*pw z f) x) :
    Γ ⊢[PRAAx] zeroVector x (c*pw z f) := by
  unfold zeroVector
  ipra_enter [hj] with [hc,hz,h] using [subst_matrix,subst_nullRows]
  exact kernel_at _ _ _ _ _ hc hz h hj

theorem full_rank (c z f : PTm n) (hc : Γ ⊢[PRAAx] le one c) (hz : Γ ⊢[PRAAx] le one z) :
    Γ ⊢[PRAAx] rank (matrix c z f) (c*pw (succ z) f) (c*pw z f) ≐ c*pw z f := by
  refine .orE (lt_or_eq_of_le (rank_bound _ _ _)) ?_ Prf.hyp0
  have bad := GaussianRationalAnnihilatorVector.vector_correct _ _ _
    (.andI (shape_matrix (Γ := Γ) c z f).wk Prf.hyp0)
  exact .botE _ (zero_nonzero_absurd _ _ (trivial_kernel _ _ _ _ hc.wk hz.wk bad.andE₂.andE₂)
    bad.andE₂.andE₁)

#print axioms full_rank

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadTensorMatrix
