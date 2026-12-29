import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdempotentTrace

/-! # Averaging a nonempty fibre with invariant sum

If the selected actions fix the columns of their sum, the
normalized sum projects onto their common fixed space. Nothing
is required of actions outside that fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 1180000
set_option maxRecDepth 17800

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra


open LeanProofs.IPRA.Foundations.FiniteLargestFiber (count subst_count)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (reciprocal subst_reciprocal rationalEq_refl)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalNaturalScaling (divide_scale)
open RationalIndependentColumns (idempotent)

variable {n : ℕ} {Γ : List (Fm PTm n)} {t A : PTm 2} {N d z y j W : PTm n}

def selectedAverage (t A : PTm 2) (N d z y j : PTm n) :=
  scaleMat (reciprocal (natCode (count t N z j))) (matSum (kept t A) N (arguments j d z y) d) d d

ipra_subst selectedAverage [subst_scaleMat,subst_reciprocal,subst_natCode,subst_count,
  subst_matSum,subst_arguments]

theorem selectedFixed.average (hc : Γ ⊢[PRAAx] le one (count t N z j))
    (h : Γ ⊢[PRAAx] selectedFixed t A N d z y j W) :
    Γ ⊢[PRAAx] matEq (matMul (selectedAverage t A N d z y j) W d d d) W d d :=
  ipra_chain matEq_trans [scaleMat_mul_right _ _ _ _ _ _,
    scaleMat_congr_matEq (rationalEq_refl _) (selectedFixed.sum h),divide_scale _ _ _ _ hc]

theorem selectedAverage.idempotent (hc : Γ ⊢[PRAAx] le one (count t N z j))
    (inv : Γ ⊢[PRAAx] selectedFixed t A N d z y j (matSum (kept t A) N (arguments j d z y) d)) :
    Γ ⊢[PRAAx] idempotent (selectedAverage t A N d z y j) d :=
  selectedFixed.average hc (selectedFixed.scale _ inv)

theorem selectedAverage.fixed_iff (W : PTm n) (hc : Γ ⊢[PRAAx] le one (count t N z j))
    (inv : Γ ⊢[PRAAx] selectedFixed t A N d z y j (matSum (kept t A) N (arguments j d z y) d)) :
    Γ ⊢[PRAAx] Fm.iff (selectedFixed t A N d z y j W)
      (matEq (matMul (selectedAverage t A N d z y j) W d d d) W d d) := by
  refine .andI (.impI (selectedFixed.average hc.wk .hyp0)) (.impI ?_)
  exact selectedFixed.congr (selectedFixed.compose W (selectedFixed.scale
    (reciprocal (natCode (count t N z j))) inv.wk)) .hyp0

#print axioms selectedFixed.average
#print axioms selectedAverage.idempotent
#print axioms selectedAverage.fixed_iff

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
