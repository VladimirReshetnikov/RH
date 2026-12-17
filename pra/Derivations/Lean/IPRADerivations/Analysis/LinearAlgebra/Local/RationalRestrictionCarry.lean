import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! # Carry a local source restriction through an integral map

For an integral nonsingular restriction U, clear the columns of
U⁻¹ W. The resulting C gives integral coordinates for W C in U.
When W is integral, the determinant valuation of C is bounded by
that of U. The same bound holds for the clearing cost of any other
matrix whose product with C is integral.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalLocalInversion (ratSmithInv subst_ratSmithInv ratSmithInv_mul_left ratSmithInv_mul_right)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero)
open RationalPrimeValuationOrder (zle_trans)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U W C A m s β : PTm n}

theorem cost_of_clearing (hp : Γ ⊢[PRAAx] prime p) (ic : Γ ⊢[PRAAx] integralRect p C s s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C s))
    (bound : Γ ⊢[PRAAx] zle (value p (determinant C s)) (ZT.ofNat β))
    (cleared : Γ ⊢[PRAAx] integralRect p (matMul A C m s s) m s) :
    Γ ⊢[PRAAx] le (clearCost p A m s) β :=
  le_congr (add_zero _) (add_zero _)
    (zle_trans (colClearMat_optimal _ _ _ _ _ hp ic nz cleared) bound)

/-- The original integral matrix clears its own inverse. -/
theorem cost_inverse (hp : Γ ⊢[PRAAx] prime p) (iu : Γ ⊢[PRAAx] integralRect p U s s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U s))
    (bound : Γ ⊢[PRAAx] zle (value p (determinant U s)) (ZT.ofNat β)) :
    Γ ⊢[PRAAx] le (clearCost p (ratSmithInv p U s) s s) β :=
  cost_of_clearing hp iu nz bound
    (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
      (ratSmithInv_mul_left _ _ _ hp nz) (integralRect_identityMat _ _ hp))

def restrictionCarry (p U W s : PTm n) :=
  colClearMat p (matMul (ratSmithInv p U s) W s s s) s s

def restrictionCoords (p U W s : PTm n) :=
  matMul (matMul (ratSmithInv p U s) W s s s) (restrictionCarry p U W s) s s s

ipra_subst restrictionCarry [subst_colClearMat,subst_matMul,subst_ratSmithInv]
ipra_subst restrictionCoords [subst_matMul,subst_ratSmithInv,subst_restrictionCarry]

theorem restriction_integral (U W s : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (restrictionCarry p U W s) s s :=
  colClearMat_integral _ _ _ _ hp

theorem restriction_factor (W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U s)) :
    Γ ⊢[PRAAx] integralRect p (restrictionCoords p U W s) s s ⋏
      matEq (matMul W (restrictionCarry p U W s) s s s)
        (matMul U (restrictionCoords p U W s) s s s) s s := by
  refine .andI (colClearMat_clears _ _ _ _ hp) (matEq_symm ?_)
  have undo := matEq_trans (matEq_symm (matMul_assoc U (ratSmithInv p U s) W s s s s))
    (matEq_trans (matMul_congr_left W s s s (ratSmithInv_mul_right _ _ _ hp nz))
      (matMul_id_left W s s))
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_congr_left _ _ _ _ undo)

theorem restriction_det (hp : Γ ⊢[PRAAx] prime p) (iu : Γ ⊢[PRAAx] integralRect p U s s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U s))
    (bound : Γ ⊢[PRAAx] zle (value p (determinant U s)) (ZT.ofNat β))
    (iw : Γ ⊢[PRAAx] integralRect p W s s) :
    Γ ⊢[PRAAx] nonzero (determinant (restrictionCarry p U W s) s) ⋏
      zle (value p (determinant (restrictionCarry p U W s) s)) (ZT.ofNat β) := by
  let V := ratSmithInv p U s
  have det := colClearMat_det_val p (matMul V W s s s) s s hp
  have cost := le_trans (cost_integral_right p V W s s s hp iw) (cost_inverse hp iu nz bound)
  refine .andI det.andE₁ ?_
  unfold restrictionCarry
  ipra_zle sl cost with -ZT.toZ_eq det.andE₂

theorem restriction_cost (hp : Γ ⊢[PRAAx] prime p) (iu : Γ ⊢[PRAAx] integralRect p U s s)
    (nz : Γ ⊢[PRAAx] nonzero (determinant U s))
    (bound : Γ ⊢[PRAAx] zle (value p (determinant U s)) (ZT.ofNat β))
    (iw : Γ ⊢[PRAAx] integralRect p W s s)
    (cleared : Γ ⊢[PRAAx] integralRect p (matMul A (restrictionCarry p U W s) m s s) m s) :
    Γ ⊢[PRAAx] le (clearCost p A m s) β := by
  have det := restriction_det hp iu nz bound iw
  exact cost_of_clearing hp (restriction_integral _ _ _ hp) det.andE₁ det.andE₂ cleared

#print axioms restriction_factor
#print axioms restriction_det
#print axioms restriction_cost

end LeanProofs.IPRA.Analysis.RationalLocalClearing
