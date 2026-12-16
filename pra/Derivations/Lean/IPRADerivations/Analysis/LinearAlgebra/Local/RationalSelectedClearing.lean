import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

/-! # A subfamily inherits the local clearing bound

Clear the entire image of the input pool by integral row operations.
The same combination clears the selected columns. Optimal clearing
on the selected block can therefore cost no more. The image map
may stack any number of tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalSelectedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockMatrices (subMat)
open RationalMatrixAlgebra
open RationalLocalClearing (clearCost rowClearMat rowClearMat_integral rowClearMat_clears
  rowClearMat_det_val clearCost_le_det_val_of_left_integral)
open RationalLocalInversion (scaleMat_eq_mul_left scalarMat)
open RationalLocalOptimalCarry (clearCost_congr_matEq optCarryCost)
open RationalPrimeValuation (ratio)
open RationalOrthogonalBasis (absorbIdxMatch)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_clear_cost (p A B W L m u idx c t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t) :
    Γ ⊢[PRAAx] le (clearCost p (matMul A (subMat B zero u m c) L m c) L c)
      (clearCost p (matMul A W L m t) L t) := by
  let V := subMat B zero u m c
  let X := matMul A W L m t
  let K := rowClearMat p X L t
  have det := rowClearMat_det_val p X L t hp
  have cleared := integralRect_congr_matEq p _ _ L t hp (wellFormedRect_matMul _ W L m t)
    (matMul_assoc K A W L L m t) (rowClearMat_clears p X L t hp)
  have short := integral_selected_columns p _ B W L m u idx c t hp sel cleared
  have test := integralRect_congr_matEq p _ _ L c hp (wellFormedRect_matMul K _ L L c)
    (matEq_symm (matMul_assoc K A V L L m c)) short
  have opt := clearCost_le_det_val_of_left_integral p (matMul A V L m c) K L c hp
    (rowClearMat_integral p X L t hp) det.andE₁ test
  have cost := PolynomialBisection.zle_congr rfl (ZT.toZ_eq det.andE₂) opt
  exact le_congr (add_zero _) (add_zero _) cost

theorem selected_carry_cost (p B W m u idx c t : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m u idx c t) :
    Γ ⊢[PRAAx] le (optCarryCost p (subMat B zero u m c) m c k)
      (optCarryCost p W m t k) := by
  let s := ratio p k.neg k.pos
  exact le_congr
    (clearCost_congr_matEq p _ _ m c hp (scaleMat_eq_mul_left s (subMat B zero u m c) m c)).eqSymm
    (clearCost_congr_matEq p _ _ m t hp (scaleMat_eq_mul_left s W m t)).eqSymm
    (selected_clear_cost p (scalarMat s m) B W m m u idx c t hp sel)

#print axioms selected_clear_cost
#print axioms selected_carry_cost

end LeanProofs.IPRA.Analysis.RationalSelectedColumns
