import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEquivariantFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantDiscard

/-! # Error estimate from a convolution projection and the restricted second moment -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalGreedySubspaceSelection (matSum matSumCellBody matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalPermutationSum (permutes subst_permutes sum_values)
open RationalSignedPairing (moved moved_at)
open RationalMatrixAverages (factors factors_sum)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open RationalMetricTraceInequalities (isMetricIsometry subst_isMetricIsometry)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixAverages (weighted weightedBody weighted_at data subst_data)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalArithmetic (multiply)
open RationalArgmin (rationalLE)
open GaussianRationalSyntheticBounds (natCode)

open RationalMatrixAverages (weightedDefect defectBody defectData)
open RationalMetricTraceInequalities (hsNormSq rectMetricAdjoint)
open RationalProjectedEnergy (smallError)

theorem weighted_bound {X E c p q V F R : PTm 2} {M G H s N J x e w z v d a α : PTm n}
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (eq : Γ ⊢[PRAAx] equivariant X E c p q V F M G s N J x e w z v α)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (mass X G H s N x)) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq G H (weighted c E N w e s) s s))
      (natCode a) := by
  have total := contraction gs gp hs hp sym idem (mixes_output X M N s x)
  have h := RationalArgmin.transitive (RationalArithmetic.multiply_monotone _ _ _
    (GaussianRationalSyntheticBounds.natCode_nonnegative d) total) bound
  exact repeated_bound gs gp hs hp pos (le_refl _)
    (repeated_of_copies H (equivariant_copies eq)) (bound_embedded gs gp hs hp pos hj h)

theorem defect_bound {X U B c p q V F R : PTm 2} {M G H A m s N J t w x y z v b α : PTm n}
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (eq : Γ ⊢[PRAAx] equivariant X (defectBody U B) c p q V F M H s N J t
      (defectData (rectMetricAdjoint G H A m s) A s m x y) w z v α)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 12))) (mass X H H s N t))
      (natCode (J*s))) :
    Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b :=
  weighted_bound hs hp hs hp sym idem pos hj eq bound

#print axioms defect_bound

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
