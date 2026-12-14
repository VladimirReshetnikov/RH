import IPRADerivations.Algebra.FiniteSeries.BinomialConvolution
import IPRADerivations.Combinatorics.BellTriangle

/-! # Commutativity and constant factors for binomial convolution

Reflection preserves the binomial weight. For a constant left factor
only index zero contributes, so the weights can be dropped. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.BellBounds (binom_zero')
open LeanProofs.IPRA.Combinatorics.BellTriangle (binom_symm)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem binomial_comm (f g : PTm 2) (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S A B m ≐ binomialConvolution g f q F R S B A m := by
  unfold binomialConvolution
  refine fold_reverse _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] with [hq,hF] using [subst_crossData]
  have h := Common.le_of_lt_succ hi
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [binom_symm h] using [subst_coeffScale]
  refine scalar_right_congr _ _ _ ?_
  ipra_rw [Common.monus_monus_of_le h] using [subst_coeffMul,subst_inst2]
  exact coeff_mul_comm _ _ _ _ _ _ hq hF

theorem binomial_constant (f : PTm 2) (q F R S A C m : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] binomialConvolution constantBody f q F R S (constantData q F C) A m ≐
      coeffMul q F R S C (inst2 f m A) := by
  refine Prf.eqTrans ?_ (cauchy_constant f q F R S C A m hq)
  apply fold_congr (binomialCross constantBody f) (crossBody constantBody f)
  ipra_enter [_hi] with [hq] using [subst_crossData,subst_constantData]
  ipra_cases (zero_or_succ (var 0 : PTm (n+1))) as [z,s] with [hq]
  · ipra_rw [z,binomial_cross_at,cross_at,binom_zero'] using [subst_inst2,subst_coeffScale]
    exact one_product _ _ _ _ _ _ hq
  · ipra_rw [s,binomial_cross_at,cross_at,constant_succ,empty_left_product]
      using [subst_inst2,subst_coeffScale,subst_coeffMul]
    exact scalar_zero_vec _ _ _

#print axioms binomial_comm
#print axioms binomial_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
