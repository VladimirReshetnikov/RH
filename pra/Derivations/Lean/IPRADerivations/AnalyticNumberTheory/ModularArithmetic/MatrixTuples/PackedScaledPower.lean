import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHornerAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedPowerIntertwine
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarLine

/-! # Powers of scalar multiples of packed matrices

Over any residue ring, multiplying a matrix by a scalar preserves
vanishing of its kth power. The matrix code need not be bounded. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q m X k : PTm n}

theorem scaled_mul_scaled (m a b X Y : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] mul Q m m m (mul Q m m m (scalarMatrix Q m a) X)
        (mul Q m m m (scalarMatrix Q m b) Y) ≐
      mul Q m m m (scalarMatrix Q m (a*b)) (mul Q m m m X Y) := by
  have h := le_trans Common.one_le_two hQ
  have slide := ipra_chain [
    ← mul_assoc m m m m X (scalarMatrix Q m b) Y h,
    ← mul_eq Q m m m (scalarMatrix_slide_any b hQ) (.eqRefl Y),
    mul_assoc m m m m (scalarMatrix Q m b) X Y h]
  exact ipra_chain [mul_assoc _ _ _ _ _ _ _ h, mul_eq _ _ _ _ (.eqRefl _) slide,
    ← mul_assoc _ _ _ _ _ _ _ h, ← mul_eq _ _ _ _ (scalarMatrix_mul a b hQ) (.eqRefl _)]

theorem matrixPower_scale (m a X k : PTm n) (hQ : Γ ⊢[PRAAx] le two Q) :
    Γ ⊢[PRAAx] matrixPower Q m (mul Q m m m (scalarMatrix Q m a) X) k ≐
      mul Q m m m (scalarMatrix Q m (pw a k)) (matrixPower Q m X k) := by
  ipra_induct k using [subst_matrixPower,subst_mul,subst_scalarMatrix,pw]
  · ipra_rw [matrixPower_zero,matrixPower_zero,pw_zero,scalarMatrix_one _ hQ]
      using [subst_mul,subst_scalarMatrix]
    exact (unit_mul hQ (unit_lt m (le_trans Common.one_le_two hQ))).eqSymm
  ipra_step [ih] with [hQ] using [subst_matrixPower,subst_mul,subst_scalarMatrix,pw]
  ipra_rw [matrixPower_succ_right _ _ _ hQ,matrixPower_succ_right _ _ _ hQ,ih,pw_succ]
    using [subst_mul,subst_scalarMatrix]
  exact scaled_mul_scaled _ _ _ _ _ hQ

theorem matrixPower_scale_zero (a : PTm n) (hQ : Γ ⊢[PRAAx] le two Q)
    (hz : Γ ⊢[PRAAx] matrixPower Q m X k ≐ zero) :
    Γ ⊢[PRAAx] matrixPower Q m (mul Q m m m (scalarMatrix Q m a) X) k ≐ zero :=
  ipra_chain [matrixPower_scale m a X k hQ, mul_eq _ _ _ _ (.eqRefl _) hz,
    mul_zero _ _ _ _ (le_trans Common.one_le_two hQ)]

#print axioms scaled_mul_scaled
#print axioms matrixPower_scale
#print axioms matrixPower_scale_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
