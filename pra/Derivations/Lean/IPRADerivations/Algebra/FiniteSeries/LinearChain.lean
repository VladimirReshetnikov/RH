import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.LinearRetraction

/-! # Linearity of the return map through two extensions

The outer return map can pull out the image of any base
element. The inner map then pulls out that base element. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_chain_linear (f g u v : PTm 2) (q D R S J r s K T U x y z w : PTm n)
    (a : Γ ⊢[PRAAx] coeffLinear f u q D R S J r s x z)
    (b : Γ ⊢[PRAAx] coeffLinear g v q J r s K T U y w) :
    Γ ⊢[PRAAx] coeffLinear (coeffChain f g) (coeffChain v u) q D R S K T U
      (pairT x y) (pairT w z) := by
  refine .andI ?_ (.andI ?_ ?_)
  · exact (coeff_chain_at v u _ w z).eqTrans
      ((congrInst2 u b.andE₁ (.eqRefl _)).eqTrans a.andE₁)
  · ipra_enter with [a,b] using [subst_homAdd,subst_coeffLinear]
    unfold homAdd
    refine (coeff_chain_at v u _ _ _).eqTrans ?_
    refine (congrInst2 u (coeff_linear_add g v _ _ _ _ _ _ _ _ _ _ _ b) (.eqRefl _)).eqTrans ?_
    exact (coeff_linear_add f u _ _ _ _ _ _ _ _ _ _ _ a).eqTrans
      (sum_congr _ _ (coeff_chain_at v u _ _ _).eqSymm (coeff_chain_at v u _ _ _).eqSymm)
  · ipra_enter with [a,b] using [subst_linearMul,subst_coeffLinear]
    unfold linearMul
    refine (coeff_chain_at v u _ _ _).eqTrans ?_
    refine (congrInst2 u ?_ (.eqRefl _)).eqTrans
      ((coeff_linear_mul f u _ _ _ _ _ _ _ _ _ _ _ a).eqTrans
        (mul_pair_congr _ _ _ _ (coeff_chain_at v u _ _ _).eqSymm (.eqRefl _)))
    exact (congrInst2 v (mul_pair_congr _ _ _ _ (.eqRefl _) (coeff_chain_at f g _ _ _))
      (.eqRefl _)).eqTrans (coeff_linear_mul g v _ _ _ _ _ _ _ _ _ _ _ b)

#print axioms coeff_chain_linear

end LeanProofs.IPRA.Algebra.FiniteSeries
