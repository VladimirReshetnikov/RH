import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoefficientWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSliceTransport

/-! # The least determinant cost of clearing a polynomial table

Compute one integral right change for all short coefficients at the
given exponent. Its determinant order is a lower bound on that of
every nonsingular integral right change passing the same tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1560000
set_option maxRecDepth 22600

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralColumns (weightedTail)
open RationalLocalClearing (colClearMat_integral colClearMat_clears colClearMat_det_val clearCost)
open RationalLocalOptimalCarry (optCarryMat optCarryCost optCarryMat_clears
  optCarryMat_det_val optCarryMat_integral optCarryCost_optimal)
open RationalMatrixAlgebra (integralRect)
open RationalPrimeValuation (nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} (A h k d : PTm n) (w : ZT n) {p : PTm n}

def coefficientBasis (p : PTm n) :=
  optCarryMat p (coefficientRows A h k d) (succ d*h) k w

def coefficientCost (p : PTm n) :=
  optCarryCost p (coefficientRows A h k d) (succ d*h) k w

theorem coefficient_basis (hp : Γ ⊢[PRAAx] prime p) :
    let U := coefficientBasis A h k d w p
    Γ ⊢[PRAAx] integralRect p U k k ⋏
      weightedTail p (ratio p w.neg w.pos) (changeTable A U h k k d) h zero k d ⋏
      nonzero (determinant U k) ⋏
      ZT.eq (RationalPrimeValuation.value p (determinant U k)) (ZT.ofNat (coefficientCost A h k d w p)) :=
  .andI (optCarryMat_integral p _ _ _ w hp)
    (.andI (weighted_of_coefficients (optCarryMat_clears p _ _ _ w hp))
      (optCarryMat_det_val p _ _ _ w hp))

theorem coefficient_minimum (U : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (int : Γ ⊢[PRAAx] integralRect p U k k) (nz : Γ ⊢[PRAAx] nonzero (determinant U k))
    (cols : Γ ⊢[PRAAx] weightedTail p (ratio p w.neg w.pos)
      (changeTable A U h k k d) h zero k d) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (coefficientCost A h k d w p)) (RationalPrimeValuation.value p (determinant U k)) :=
  optCarryCost_optimal p _ U _ k w hp int nz (coefficients_of_weighted cols)

theorem cost_of_maps {E W L : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (maps : Γ ⊢[PRAAx] sliceMaps p (ratio p w.neg w.pos) A E W h L k d) :
    Γ ⊢[PRAAx] le (coefficientCost A h k d w p) (clearCost p W L k) := by
  have det := colClearMat_det_val p W L k hp
  have col := weighted_images hp maps (colClearMat_clears p W L k hp)
  have cmp := coefficient_minimum A h k d w _ hp (colClearMat_integral p W L k hp) det.andE₁ col
  exact ZT.le_of_ofNat_le (PolynomialBisection.zle_congr rfl (ZT.toZ_eq det.andE₂) cmp)

#print axioms coefficient_basis
#print axioms coefficient_minimum
#print axioms cost_of_maps

end LeanProofs.IPRA.Analysis.RationalGraphColumns
