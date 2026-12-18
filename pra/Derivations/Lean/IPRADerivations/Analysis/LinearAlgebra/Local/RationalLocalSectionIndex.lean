import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Core.LinearCombination

/-! # Exact cost of a rational map with an integral section

For A : d → k and Y : k → q, suppose Y and Y A are integral at p and
A T Y = I for an integral T. Then the clearing cost of A is precisely
the valuation of the row lattice of Y. In one direction a row basis
of Y clears A. In the other, any matrix clearing A gives an integral
combination of the rows of Y by multiplying by A T. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.Analysis.RationalLocalLattice

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open PolynomialBisection (zle_congr)
open RationalFullRankSolver (fullColumns full_of_left_inverse left_inverse)
open RationalLocalClearing (clearCost rowClearMat rowClearMat_det_val rowClearMat_clears
  clearCost_le_det_val_of_left_integral)
open RationalLocalJacobi (hasFullColRank_of_leftInv)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value congr_value)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Y A T C k q d : PTm n}

theorem local_rank (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] fullColumns Y q k) :
    Γ ⊢[PRAAx] hasFullColRank p Y q k :=
  hasFullColRank_of_leftInv _ _ _ _ _ hp (width_le h) (left_inverse _ _ _ h)

theorem bound_of_section (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T d q)
    (inv : Γ ⊢[PRAAx] matEq (matMul (matMul A T k d q) Y k q k) (identityMat k) k k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C k))
    (clear : Γ ⊢[PRAAx] integralRect p (matMul C A k k d) k d) :
    Γ ⊢[PRAAx] zle (rowLatticeVal p Y q k) (value p (determinant C k)) := by
  let W := matMul (matMul C A k k d) T k d q
  have w := integralRect_matMul _ _ _ _ _ _ hp clear it
  have eq := matEq_trans (matMul_congr_left Y k q k (matMul_assoc C A T k k d q))
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right C k k k inv) (matMul_id_right C k k)))
  have det := congr_value p _ _ hp nz (determinant_congr_matEq _ _ k eq)
  have low := rowLatticeVal_le_of_integral_comb p Y W q k hp
    (width_le (full_of_left_inverse inv)) w det.andE₁
  exact zle_congr rfl (ZT.toZ_eq det.andE₂) low.andE₂

theorem index_of_section (hp : Γ ⊢[PRAAx] prime p)
    (it : Γ ⊢[PRAAx] integralRect p T d q)
    (inv : Γ ⊢[PRAAx] matEq (matMul (matMul A T k d q) Y k q k) (identityMat k) k k)
    (iy : Γ ⊢[PRAAx] integralRect p Y q k)
    (clear : Γ ⊢[PRAAx] integralRect p (matMul Y A q k d) q d) :
    Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p Y q k) (ZT.ofNat (clearCost p A k d)) := by
  have full := full_of_left_inverse inv
  have wd := width_le full
  refine zle_antisymm ?_ ?_
  · have det := rowClearMat_det_val p A k d hp
    have low := bound_of_section hp it inv det.andE₁ (rowClearMat_clears p A k d hp)
    exact zle_congr rfl (ZT.toZ_eq det.andE₂) low
  · have det := rowBasis_det_val p Y q k hp wd (local_rank hp full)
    have int := integralRect_matMul _ _ _ _ _ _ hp (rowBasisCoord_integral p Y q k hp wd) iy
    have cost := clearCost_le_det_val_of_left_integral p A (rowBasis p Y q k) k d hp
      int det.andE₁ (row_basis_integral hp full clear)
    exact zle_congr rfl (ZT.toZ_eq det.andE₂) cost

#print axioms bound_of_section
#print axioms index_of_section

end LeanProofs.IPRA.Analysis.RationalLocalLattice
