import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictedColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScalarClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Charging a denominator only on the image of a correction

Suppose that dP has an integral extension from the span of F and that
P agrees there with an integral matrix up to a map factoring through k
coordinates. The local cost on the saturated span is at most k times
the order of d. Neither factor in the correction needs to be integral.
The number of input columns gives a second bound for large k. -/

set_option autoImplicit false
set_option maxHeartbeats 3120000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalSyntheticBounds (natCode)
open PolynomialBisection (zle_congr)
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalFullRankSolver (fullColumns leftInverse left_inverse)
open RationalIndependentColumns (right_of_equal_width)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan row_basis_full rowBasis_span_eq
  rowBasisCoord_integral rowBasisSpan_integral width_le)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub integralRect_matSub)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p P F Y H B C U m b r k d : PTm n}

theorem restriction_le_ambient (P F m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (wd : Γ ⊢[PRAAx] le r b) :
    Γ ⊢[PRAAx] le (restrictionCost p P F m b r) (clearCost p P m b) :=
  cost_integral_right p P _ m b r hp (rowBasisSpan_integral p F b r hp wd)

theorem cost_of_scaled_rows (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (scaled : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) P m b) m b) :
    Γ ⊢[PRAAx] le (clearCost p P m b) (m * val p d) := by
  let D := scaleMat (natCode d) (identityMat m) m m
  have num := integral_normalize p one (ZT.ofNat d) hp (le_refl _) (not_dvd_one_of_prime hp)
  have ok := integralRect_scaleMat p _ _ m m hp num (integralRect_identityMat p m hp)
  have clear := integralRect_congr_matEq p _ _ m b hp (wellFormedRect_matMul D P m m b)
    (by dsimp only [D]; ipra_mat_expr) scaled
  have det := scalar_value p d m hp hd
  have opt := clearCost_le_det_val_of_left_integral p P D m b hp ok det.andE₁ clear
  exact ZT.le_of_ofNat_le (zle_congr rfl (ZT.toZ_eq det.andE₂) opt)

/-- The image factor B may have dependent columns. -/
theorem cost_of_scaled_factor (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (scaled : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) Y m b) m b)
    (factor : Γ ⊢[PRAAx] matEq (matMul B C m k b) Y m b) :
    Γ ⊢[PRAAx] le (clearCost p Y m b) (k * val p d) := by
  ipra_cases (lt_or_le m k) as [wide,wd] with [hp,hd,scaled,factor]
  · exact le_trans (cost_of_scaled_rows hp hd scaled)
      (mul_le_mul_right _ (le_trans (le_succ_self _) wide))
  let Q := rowBasisCoord p B m k
  have iq := rowBasisCoord_integral p B m k hp wd
  have clear := integralRect_congr_matEq p _ _ k b hp
    (wellFormedRect_scaleMat (natCode d) (matMul Q Y k m b) k b)
    (matEq_symm (RationalMatrixScaling.scaleMat_mul_left (natCode d) Q Y k m b))
    (integralRect_matMul p Q _ k m b hp iq scaled)
  exact le_trans (clearCost_le_of_integral_factor hp (rowBasisSpan_integral p B m k hp wd)
    (span_coordinates hp wd factor)) (cost_of_scaled_rows hp hd clear)

theorem cost_integral_remainder (P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ih : Γ ⊢[PRAAx] integralRect p H m b) :
    Γ ⊢[PRAAx] le (clearCost p P m b) (clearCost p (matSub P H m b) m b) := by
  let Y := matSub P H m b
  let L := colClearMat p Y m b
  have il := colClearMat_integral p Y m b hp
  have eq : Γ ⊢[PRAAx] matEq (matMul P L m b b)
      (matAdd (matMul Y L m b b) (matMul H L m b b) m b) m b := by
    dsimp only [Y]
    ipra_mat_expr
  have clear := integralRect_congr_matEq p _ _ m b hp (wellFormedRect_matMul P L m b b) eq
    (integralRect_matAdd p _ _ m b hp (colClearMat_clears p Y m b hp)
      (integralRect_matMul p H L m b b hp ih il))
  have det := colClearMat_det_val p Y m b hp
  have opt := colClearMat_optimal p P L m b hp il det.andE₁ clear
  exact ZT.le_of_ofNat_le (zle_congr rfl (ZT.toZ_eq det.andE₂) opt)

theorem cost_of_scaled_correction (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (scaled : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) P m b) m b)
    (ih : Γ ⊢[PRAAx] integralRect p H m b)
    (factor : Γ ⊢[PRAAx] matEq (matMul B C m k b) (matSub P H m b) m b) :
    Γ ⊢[PRAAx] le (clearCost p P m b) (k * val p d) := by
  have num := integral_normalize p one (ZT.ofNat d) hp (le_refl _) (not_dvd_one_of_prime hp)
  have sub := integralRect_matSub hp scaled (integralRect_scaleMat p _ H m b hp num ih)
  refine le_trans (cost_integral_remainder P hp ih) (cost_of_scaled_factor hp hd ?_ factor)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (by ipra_mat_expr) sub

/-- The equalities are needed only on the columns of F. In particular,
no bounds for P or its denominators off their span enter either estimate. -/
theorem restriction_of_scaled_correction (hp : Γ ⊢[PRAAx] prime p)
    (hf : Γ ⊢[PRAAx] fullColumns F b r) (hd : Γ ⊢[PRAAx] le one d)
    (iu : Γ ⊢[PRAAx] integralRect p U m b) (ih : Γ ⊢[PRAAx] integralRect p H m b)
    (scaled : Γ ⊢[PRAAx] matEq (matMul (scaleMat (natCode d) P m b) F m b r)
      (matMul U F m b r) m r)
    (factor : Γ ⊢[PRAAx] matEq (matMul B C m k r) (matMul (matSub P H m b) F m b r) m r) :
    Γ ⊢[PRAAx] le (restrictionCost p P F m b r) (r * val p d) ⋏
      le (restrictionCost p P F m b r) (k * val p d) := by
  let S := rowBasisSpan p F b r
  let Z := leftInverse (rowBasis p F b r) r r
  have iS := rowBasisSpan_integral p F b r hp (width_le hf)
  have inv := right_of_equal_width (.eqRefl _) (left_inverse _ _ _ (row_basis_full hp hf))
  have span : Γ ⊢[PRAAx] matEq (matMul F Z b r r) S b r :=
    matEq_trans (matMul_congr_left Z b r r (rowBasis_span_eq p F b r hp (width_le hf)))
      (matMul_inverse_pair_right S b inv)
  have read : Γ ⊢[PRAAx] matEq (scaleMat (natCode d) (matMul P S m b r) m r)
      (matMul U S m b r) m r :=
    ipra_chain matEq_trans [
      matEq_symm (RationalMatrixScaling.scaleMat_mul_right (natCode d) P S m b r),
      matEq_symm (matMul_replace_right (scaleMat (natCode d) P m b) m span),
      matMul_congr_left Z m r r scaled, matMul_replace_right U m span]
  have clear := integralRect_congr_matEq p _ _ m r hp (wellFormedRect_scaleMat _ _ _ _) read
    (integralRect_matMul p U S m b r hp iu iS)
  refine .andI (cost_of_scaled p _ m r d hp hd clear)
    (cost_of_scaled_correction hp hd clear (integralRect_matMul p H S m b r hp ih iS)
      (B := B) (C := matMul C Z k r r) ?_)
  refine matEq_trans (matMul_replace_left Z r factor)
    (matEq_trans (matMul_replace_right (matSub P H m b) m span) ?_)
  ipra_mat_expr

#print axioms restriction_le_ambient
#print axioms cost_of_scaled_rows
#print axioms cost_of_scaled_factor
#print axioms cost_integral_remainder
#print axioms cost_of_scaled_correction
#print axioms restriction_of_scaled_correction

end LeanProofs.IPRA.Analysis.RationalLocalClearing
