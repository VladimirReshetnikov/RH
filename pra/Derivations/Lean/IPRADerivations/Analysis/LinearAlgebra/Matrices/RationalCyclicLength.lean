import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalParallelogram

/-! # A difference after applying a rectangular map

The generator need only preserve the pulled back form. This form
can be singular because all positivity arguments take place in
the target. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalIndependentColumns (gram_product difference_length columnCap subst_columnCap column_cap_at column_mul)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm bilinearForm_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (colVec subst_colVec colVec_congr_matEq rationalLE_of_rationalEq
  rationalLE_of_rationalEq_left rationalLE_of_rationalEq_right)
open RationalArgmin (rationalEq rationalLE subst_rationalLE)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans rationalEq_recode multiply_one_right)
open RationalArithmetic (multiply add subst_multiply)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_multiply natCode_add)
open private quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

def preserves (G U T N m : PTm n) :=
  let H := metricGram G U N m
  matEq (metricGram H T m m) H m m

ipra_subst preserves

theorem pullback (G U x N m : PTm n) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul U x N m one) N)
      (quadForm (metricGram G U N m) x m) :=
  matEq_at (gram_product G U x N m one) (le_refl one) (le_refl one)

theorem invariant (G U T N m x : PTm n) (e : Γ ⊢[PRAAx] preserves G U T N m) :
    Γ ⊢[PRAAx] rationalEq (quadForm G (matMul U (matMul T x m m one) N m one) N)
      (quadForm G (matMul U x N m one) N) :=
  rationalEq_trans (pullback G U _ N m)
    (rationalEq_trans (pullback _ T x m m)
    (rationalEq_trans (bilinearForm_congr_matEq e) (rationalEq_symm (pullback G U x N m))))

theorem stretch (a : PTm n) :
    Γ ⊢[PRAAx] multiply a (natCode (two+two)) ≐ add (add a a) (add a a) := by
  have double : Γ ⊢[PRAAx] multiply a (natCode two) ≐ add a a := by
    have eq : Γ ⊢[PRAAx] add (natCode one) (natCode one) ≐ natCode two := by
      refine (natCode_add _ _).eqTrans ?_
      ipra_congr (natCode (var 0) : PTm 1) with [show Γ ⊢[PRAAx] one+one ≐ two by ipra_ring]
    refine (RationalAlgebra.multiply_congr (.eqRefl _) eq.eqSymm).eqTrans ?_
    refine (RationalAlgebra.multiply_add _ _ _).eqTrans ?_
    exact RationalDivision.add_rationalEq_congr
      (rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a))
      (rationalEq_trans (rationalEq_of_eq (multiply_one_right a)) (rationalEq_recode a))
  exact (RationalAlgebra.multiply_congr (.eqRefl _) (natCode_add two two).eqSymm).eqTrans
    ((RationalAlgebra.multiply_add _ _ _).eqTrans (RationalAlgebra.add_congr double double))

theorem difference_bound (G U T N m x a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G N) (piv : Γ ⊢[PRAAx] positivePivots G N)
    (e : Γ ⊢[PRAAx] preserves G U T N m)
    (h : Γ ⊢[PRAAx] rationalLE (quadForm G (matMul U x N m one) N) a) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (matMul U (matMul (difference T m) x m m one) N m one) N)
      (multiply a (natCode (two+two))) := by
  have eq := matEq_trans (matMul_congr_right U N m one (diff_apply (Γ := Γ) T x m one))
    (matMul_sub_right _ _ _ _ _ _)
  have v := rationalLE_of_rationalEq_left (rationalEq_symm (invariant G U T N m x e)) h
  exact rationalLE_of_rationalEq (quadForm_congr_vec (matEq_symm eq))
    (rationalEq_of_eq (stretch a).eqSymm) (difference_length _ _ _ _ _ _ sym piv h v)

#print axioms difference_bound

end LeanProofs.IPRA.Analysis.RationalCyclicAction
