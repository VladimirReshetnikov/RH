import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScalarVolume
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeLabel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralVolume

/-! # Exact index of scalar multiples of an integral kernel -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat)
open RationalIntegralSplitting (head coords nullity construct subst_head subst_coords subst_nullity)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric inRegAlg)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalArgmin (rationalEq)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P K D E a u v h W p m b T X Y : PTm n}
open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (integerMatrix determinant_denominator_one)
open RationalPrimeValuation (nonzero)
open RationalBlockTriangular (zeroMat)
open RationalIntegralSplitting (integral_coordinates)
open RationalCosetCode (code subst_code congruent witness subst_witness)

open RationalAbsoluteProduct (abs_congr)
open RationalDivision (rationalEq_trans rationalEq_symm)
open RationalOrthogonalBasis (natCode_inj)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

theorem kernel_index (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (iw : Γ ⊢[PRAAx] integerMatrix W h) (nz : Γ ⊢[PRAAx] nonzero (determinant W h)) :
    let S := restrictScalar P W u v h
    let p := nullity P (u*h) (v*h)
    let r := monus v (count P u v h)
    Γ ⊢[PRAAx] integerMatrix S p ⋏ nonzero (determinant S p) ⋏
      weight S p ≐ pw (weight W h) r := by
  intro S p r
  have is' := restrict_integer P u v iw
  have vol := (kernel_volume field hp hw hh).andE₂.andE₂
  have a := abs_integer _ (determinant_denominator_one _ _ iw)
  have b := abs_integer _ (determinant_denominator_one _ _ is')
  have eq : Γ ⊢[PRAAx] weight S p ≐ pw (weight W h) r :=
    natCode_inj (rationalEq_trans (rationalEq_symm b)
      (rationalEq_trans (abs_congr vol) (absolute_power r a)))
  exact .andI is' (.andI (le_congr (.eqRefl _) eq.eqSymm (pw_one_le nz _)) eq)

theorem kernel_bound {N j : PTm n} (field : Γ ⊢[PRAAx] isRatField E a h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E a u v h P)
    (hw : Γ ⊢[PRAAx] inRegAlg E a h W) (hh : Γ ⊢[PRAAx] le one h)
    (iw : Γ ⊢[PRAAx] integerMatrix W h) (nz : Γ ⊢[PRAAx] nonzero (determinant W h))
    (size : Γ ⊢[PRAAx] le (weight W h) N) (rank : Γ ⊢[PRAAx] le (monus v (count P u v h)) j) :
    let S := restrictScalar P W u v h
    let p := nullity P (u*h) (v*h)
    Γ ⊢[PRAAx] integerMatrix S p ⋏ nonzero (determinant S p) ⋏ le (weight S p) (pw N j) := by
  have t := kernel_index field hp hw hh iw nz
  exact .andI t.andE₁ (.andI t.andE₂.andE₁ (le_congr t.andE₂.andE₂.eqSymm (.eqRefl _)
    (le_trans (pw_le_pw_exp nz rank) (pw_le_pw j size))))

#print axioms kernel_index
#print axioms kernel_bound

end LeanProofs.IPRA.Analysis.RationalBlockRank
