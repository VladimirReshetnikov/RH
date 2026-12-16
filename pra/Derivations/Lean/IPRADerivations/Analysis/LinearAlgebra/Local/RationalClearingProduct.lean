import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalOptimalCarry

/-! # Local clearing costs of rectangular products

An integral matrix on either side cannot increase the cost. For two
arbitrary factors first clear the right factor on its columns, then
clear the resulting product. The two determinant costs add. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalMatrixAlgebra
open RationalPrimeValuation (congr_value value_multiply)
open RationalPrimeValuationOrder (value_one)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cost_integral (p A m k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p A m k) :
    Γ ⊢[PRAAx] clearCost p A m k ≐ zero := by
  have oneVal := value_one p hp
  have unit := congr_value p _ _ hp oneVal.andE₁ (determinant_identityMat k)
  have clear := integralRect_congr_matEq p _ _ m k hp (wellFormedRect_matMul A (identityMat k) m k k)
    (matMul_id_right A m k) int
  have price := colClearMat_optimal p A _ m k hp (integralRect_identityMat p k hp) unit.andE₁ clear
  have z := zle_congr rfl ((ZT.toZ_eq unit.andE₂).trans (ZT.toZ_eq oneVal.andE₂)) price
  exact le_antisymm (le_congr (add_zero _) (add_zero _) z) (zero_le _)

theorem cost_integral_right (p A B m k r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p B k r) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A B m k r) m r) (clearCost p A m k) := by
  let K := rowClearMat p A m k
  have det := rowClearMat_det_val p A m k hp
  have clear := integralRect_congr_matEq p _ _ m r hp (wellFormedRect_matMul K _ m m r)
    (matEq_symm (matMul_assoc K A B m m k r))
    (integralRect_matMul p _ B m k r hp (rowClearMat_clears p A m k hp) int)
  have opt := clearCost_le_det_val_of_left_integral p _ K m r hp
    (rowClearMat_integral p A m k hp) det.andE₁ clear
  exact le_congr (add_zero _) (add_zero _) (zle_congr rfl (ZT.toZ_eq det.andE₂) opt)

theorem cost_integral_left (p A B m k r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (int : Γ ⊢[PRAAx] integralRect p A m k) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A B m k r) m r) (clearCost p B k r) := by
  let K := colClearMat p B k r
  have det := colClearMat_det_val p B k r hp
  have clear := integralRect_congr_matEq p _ _ m r hp (wellFormedRect_matMul _ K m r r)
    (matMul_assoc A B K m k r r)
    (integralRect_matMul p A _ m k r hp int (colClearMat_clears p B k r hp))
  have opt := colClearMat_optimal p _ K m r hp (colClearMat_integral p B k r hp) det.andE₁ clear
  exact le_congr (add_zero _) (add_zero _) (zle_congr rfl (ZT.toZ_eq det.andE₂) opt)

theorem cost_product (p A B m k r : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A B m k r) m r) (clearCost p A m k + clearCost p B k r) := by
  let U := colClearMat p B k r
  let C := matMul A (matMul B U k r r) m k r
  let V := colClearMat p C m r
  let D := matMul U V r r r
  let X := matMul A B m k r
  have cost := cost_integral_right p A _ m k r hp (colClearMat_clears p B k r hp)
  have left := colClearMat_det_val p B k r hp
  have right := colClearMat_det_val p C m r hp
  have prod := value_multiply p _ _ hp left.andE₁ right.andE₁
  have det := congr_value p _ _ hp prod.andE₁ (determinant_matMul U V r)
  have int := integralRect_matMul p U V r r r hp (colClearMat_integral p B k r hp)
    (colClearMat_integral p C m r hp)
  have clear := integralRect_congr_matEq p _ _ m r hp (wellFormedRect_matMul X D m r r)
    (matEq_trans (matEq_symm (matMul_assoc X U V m r r r))
      (matMul_congr_left V m r r (matMul_assoc A B U m k r r)))
    (colClearMat_clears p C m r hp)
  have opt := colClearMat_optimal p X D m r hp int det.andE₁ clear
  have h : Γ ⊢[PRAAx] zle (ZT.ofNat (clearCost p X m r))
      (ZT.ofNat (clearCost p A m k + clearCost p B k r)) := by
    ipra_zle zsl opt + sl cost with -ZT.toZ_eq det.andE₂ - ZT.toZ_eq prod.andE₂ -
      ZT.toZ_eq left.andE₂ - ZT.toZ_eq right.andE₂
  exact le_congr (add_zero _) (add_zero _) h

#print axioms cost_integral
#print axioms cost_product

end LeanProofs.IPRA.Analysis.RationalLocalClearing
