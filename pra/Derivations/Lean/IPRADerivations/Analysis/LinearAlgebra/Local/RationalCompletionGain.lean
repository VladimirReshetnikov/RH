import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGramDefect

/-! # Pricing a completion before choosing the auxiliary columns

For any full-rank system T with p^b T integral, the gain on a
coordinate completion of V is at least μ(TV) − μ(T) − cb. Here μ
is the valuation of the row lattice and c is the number of added
columns. No minor of the completed basis occurs in this bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalGramDefect

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero ratio)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (hasFullColRank rowLatticeVal rowLatticeVal_antitone filteredRowBasis
  filteredRowBasisCoord filteredRowBasisCoord_integral filteredRowBasis_eq_coord_T filteredRowCost)
open RationalLocalOptimalCarry (auxClearCost_le_mul_of_scaled_integral)
open RationalLocalDefect (matEq_hcat_subMat filtered_stack_defect_eq filteredStackGain_stabilizes_at_exp)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalOrthogonalBasis (absorbIdxMatch)
open RationalSelectedColumns (scaled_coordinate_columns)
open PolynomialBisection (zle_refl zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def shortGain (p T V M N u c b : PTm n) :=
  rowLatticeVal p (matMul T V M N u) M u - rowLatticeVal p T M N - ZT.ofNat (c*b)

theorem completion_gain (p B V T M u c b idx : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (size : Γ ⊢[PRAAx] le (u+c) M)
    (rank : Γ ⊢[PRAAx] hasFullColRank p T M (u+c))
    (basis : Γ ⊢[PRAAx] nonzero (determinant B (u+c)))
    (first : Γ ⊢[PRAAx] matEq (subMat B zero zero (u+c) u) V (u+c) u)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B (identityMat (u+c)) (u+c) u idx c (u+c))
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (ratio p b zero) T M (u+c)) M (u+c)) :
    Γ ⊢[PRAAx] hasFullColRank p (matMul T V M (u+c) u) M u ⋏
      zle (shortGain p T V M (u+c) u c b) (gramGain p T B M u c (bestShift p T B M u c)) := by
  let N := u+c
  let Y := subMat B zero zero N u
  let Z := subMat B zero u N c
  let C := filteredRowBasisCoord p T Z M N c
  let D := filteredRowBasis p T Z M N c
  have split := nonzero_of_rationalEq basis (determinant_congr_matEq _ _ N
    (matEq_symm (matEq_hcat_subMat B N u c)))
  have full := (filtered_stack_defect_eq p T Y Z M u c hp size rank split).andE₁
  have fac : Γ ⊢[PRAAx] matEq (matMul D Y N N u) (matMul C (matMul T V M N u) N M u) N u :=
    matEq_trans (matMul_congr_right D N N u first)
      (matEq_trans (matMul_congr_left V N N u (filteredRowBasis_eq_coord_T p T Z M N c))
        (matMul_assoc C T V N M N u))
  have bound := rowLatticeVal_antitone p (matMul D Y N N u) (matMul T V M N u) C N M u hp
    (le_add_right u c) (le_trans (le_add_right u c) size)
    (filteredRowBasisCoord_integral p T Z M N c hp size) fac full
  have cost := auxClearCost_le_mul_of_scaled_integral p T Z M N c b hp size
    (scaled_coordinate_columns _ _ _ _ _ _ _ _ _ hp sel int)
  have best := filteredStackGain_stabilizes_at_exp p T Y Z M u c (bestShift p T B M u c)
    hp full (zle_refl _)
  refine .andI bound.andE₁ (zle_congr rfl (ZT.toZ_eq best).symm ?_)
  unfold shortGain filteredRowCost
  ipra_zle zsl bound.andE₂ + sl cost

#print axioms completion_gain

end LeanProofs.IPRA.Analysis.RationalGramDefect
