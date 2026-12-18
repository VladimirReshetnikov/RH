import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSumSplit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSupportedTranslation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledLower

/-! # Controlling one row after projection

A perturbation in a matrix family changes any single projected row
by at most its total energy. A uniform row budget divided by the
number of rows suffices, without bounds on individual coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (multiply multiply_monotone)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq)
open RationalDivision (rationalEq_refl)
open RationalEnergyComparison (cancel_scale)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixAverages (weightedBody weighted_at data subst_data)
open RationalMatrixTraceAndProjectors (matSub diagSumBody inst2_diagSumBody)
open RationalMetricTraceInequalities (hsNormSq hsNormSq_congr_matEq)
open RationalNonnegativeFiniteSums (entry_le_sum)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z : PTm 2}
  {s G H M N x y z i D a : PTm n}

theorem mix_complement (M i : PTm n) (h : Γ ⊢[PRAAx] splits Z Y X N z y x s) :
    Γ ⊢[PRAAx] matEq (matSub (mix Z M s N z i) (mix X M s N x i) s s) (mix Y M s N y i) s s := by
  unfold mix RationalMatrixAverages.weighted
  refine sum_complement (N := N) (s := s) (U := weightedBody rowBody Z) (V := weightedBody rowBody Y)
    (W := weightedBody rowBody X) (x := data (pairT M i) z s) (y := data (pairT M i) y s)
    (z := data (pairT M i) x s) ?_
  unfold splits
  ipra_enter [hj] with [h] using [subst_splits,subst_inst2,subst_matEq,subst_matAdd,subst_data]
  refine matEq_trans (matEq_of_eq (weighted_at rowBody Z _ _ _ _)) ?_
  refine matEq_trans ?_ (matEq_symm (matAdd_congr_matEq (matEq_of_eq (weighted_at rowBody Y _ _ _ _))
    (matEq_of_eq (weighted_at rowBody X _ _ _ _))))
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (splits_at h hj))
    (scaleMat_add _ _ _ _ _)

theorem mix_le_mass (X : PTm 2) (x : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N) (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (hsNormSq G H (mix X M s N x i) s s) (mass X G H s N x) := by
  let y := parameters M N s x
  have p := mixes_output (Γ := Γ) X M N s x
  have row := entry_le_sum _ _ _ _ hi (mass_rows (output X) N y gs gp hs hp)
  refine transitive (rationalLE_congr ?_ (.eqRefl _) row) (contraction gs gp hs hp sym idem p)
  rw [inst2_diagSumBody]
  exact (cross_at _ _ _ _ _ _ _ hi hi).eqTrans (hsNormSq_congr_matEq (mix_at p hi))

theorem mix_of_rowCaps
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N) (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (hi : Γ ⊢[PRAAx] lt i N) (bound : Γ ⊢[PRAAx] rowCaps X G H s N x (N*D) a) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (hsNormSq G H (mix X M s N x i) s s)) (natCode a) := by
  have hn := le_trans (Common.one_le_succ _) hi
  have h := mix_le_mass X x gs gp hs hp sym idem hi
  have step := multiply_monotone _ _ _ (natCode_nonnegative (N*D)) h
  refine cancel_scale hn (rationalLE_congr ?_ (natCode_multiply N a).eqSymm
    (transitive step (mass_of_rowCaps bound)))
  exact (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)).eqTrans (multiply_associative _ _ _)

#print axioms mix_complement
#print axioms mix_le_mass
#print axioms mix_of_rowCaps

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
