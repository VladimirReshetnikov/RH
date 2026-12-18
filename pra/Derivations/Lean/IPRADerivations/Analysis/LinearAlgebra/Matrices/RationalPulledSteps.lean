import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPulledVolume
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectionCommutation

/-! # Scalar factors attached to the individual steps of a commuting chain

Scaling each operator by t(i) preserves commutation. The product of the
new operators is the old product scaled by the product of the t(i).
In particular a common scale q contributes q^m on a chain of length m. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalPulledMetric

open_ipra
open RationalArithmetic (multiply)
open RationalCyclicAction (commute_scale subst_commutes)
open RationalDivision (rationalEq_refl)
open RationalLiftChainExchange (matProd matProd_zero matProd_succ subst_matProd
  ratProd ratProd_zero ratProd_succ subst_ratProd ratProd_const)
open RationalLiftChainExchange renaming inst1 → readAt, subst_inst1 → subst_readAt
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S : PTm 2} {d : PTm 1} {m x : PTm n}

def steps (t S : PTm 2) (d : PTm 1) :=
  let b := readAt d (var 1 : PTm 2)
  scaleMat t S b b

theorem steps_at (t S : PTm 2) (d : PTm 1) (i x : PTm n) :
    inst2 (steps t S d) i x = scaleMat (inst2 t i x) (inst2 S i x) (readAt d x) (readAt d x) := by
  simp only [steps,inst2,subst_scaleMat,subst_readAt,Syn.subst_var,Matrix.cons_val_one,
    Matrix.cons_val_zero]

theorem commuting_steps (t : PTm 2) (h : Γ ⊢[PRAAx] commuting S d m x) :
    Γ ⊢[PRAAx] commuting (steps t S d) d m x := by
  unfold commuting
  ipra_enter [hi,hj] with [h] using [subst_commuting,subst_readAt,subst_commutes]
  rw [steps_at,steps_at]
  exact matEq_symm (commute_scale _ (matEq_symm (commute_scale _ (commuting_at h hi hj))))

private theorem mul_scaled (u v A B b : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scaleMat u A b b) (scaleMat v B b b) b b b)
      (scaleMat (multiply v u) (matMul A B b b b) b b) b b :=
  matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scaleMat_mul_right _ _ _ _ _ _))
      (scaleMat_scaleMat _ _ _ _ _))

theorem product_steps (t S : PTm 2) (d : PTm 1) (m x : PTm n) :
    let b := readAt d x
    Γ ⊢[PRAAx] matEq (matProd (steps t S d) d m x)
      (scaleMat (ratProd t m x) (matProd S d m x) b b) b b := by
  dsimp only
  ipra_binduct m using [subst_matEq,subst_matProd,subst_readAt,subst_scaleMat,subst_ratProd]
  · ipra_rw [matProd_zero,matProd_zero,ratProd_zero] using [subst_matEq,subst_scaleMat]
    exact matEq_symm (scaleMat_one _ _ _)
  · ipra_step [ih] using [subst_matEq,subst_matProd,subst_readAt,subst_scaleMat,subst_ratProd]
    ipra_rw [matProd_succ,matProd_succ,ratProd_succ] using [subst_matEq,subst_scaleMat]
    rw [steps_at]
    exact matEq_trans (matMul_congr_right _ _ _ _ ih) (mul_scaled _ _ _ _ _)

theorem product_common (q : PTm 1) (S : PTm 2) (d : PTm 1) (m x : PTm n) :
    let b := readAt d x
    Γ ⊢[PRAAx] matEq (matProd (steps (common q) S d) d m x)
      (scaleMat (power (readAt q x) m) (matProd S d m x) b b) b b :=
  matEq_trans (product_steps _ _ _ _ _) (scaleMat_congr_matEq (ratProd_const q m x) (matEq_refl _ _ _))

#print axioms steps_at
#print axioms commuting_steps
#print axioms product_steps
#print axioms product_common

end LeanProofs.IPRA.Analysis.RationalPulledMetric
