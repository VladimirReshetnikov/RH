import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRestrictedTraces
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedOrbit

/-! # Iterating a scaled action on lattice generators

If P I = b (I W), then P^j I = b^j (I W^j) for every j.
The matrix I may have any number of columns. -/

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalCyclicProduct

open_ipra
open RationalCyclicAction (power subst_power power_zero power_succ power_intertwine
  scale_power_succ)
open RationalDivision (rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_one scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_nat_scale (b W k j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (scaleMat (natCode b) W k k) k j)
      (scaleMat (natCode (pw b j)) (power W k j) k k) k k := by
  ipra_binduct j using [subst_matEq,subst_power,subst_scaleMat,subst_natCode,pw]
  · ipra_rw* [power_zero,pw_zero] using [subst_matEq,subst_scaleMat,subst_natCode]
    exact matEq_symm (scaleMat_one _ _ _)
  · ipra_step [ih]
    ipra_scope i _ _ shifting [b,W,k]
    ipra_rw* [power_succ] using [subst_matEq,subst_scaleMat]
    refine matEq_trans (scaleMat_mul_right _ _ _ _ _ _) ?_
    refine matEq_trans ?_ (matEq_symm (scale_power_succ b' i _ k' k'))
    exact scaleMat_congr_matEq (rationalEq_refl _) (matEq_trans
      (matMul_congr_right W' k' k' k' ih) (scaleMat_mul_left _ _ _ _ _ _))

theorem twisted_lattice {P I W d k b : PTm n} (j : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul P I d d k)
      (scaleMat (natCode b) (matMul I W d k k) d k) d k) :
    Γ ⊢[PRAAx] matEq (matMul (power P d j) I d d k)
      (scaleMat (natCode (pw b j)) (matMul I (power W k j) d k k) d k) d k := by
  have step := matEq_trans h (matEq_symm (scaleMat_mul_left (natCode b) I W d k k))
  exact ipra_chain matEq_trans [power_intertwine j step,
    matMul_congr_right I d k k (power_nat_scale b W k j),
    scaleMat_mul_left (natCode (pw b j)) I (power W k j) d k k]

#print axioms power_nat_scale
#print axioms twisted_lattice

end LeanProofs.IPRA.Analysis.RationalCyclicProduct
