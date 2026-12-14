import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightShift

/-! Split the clearing degree between two exponential terms.

Combine the rational binomial identity with the clearing shift before
reducing either side. For an exponent of order at least two we can
allocate twice each summation index to its own denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_product (p d v i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p (d+v) (i+j)) (natCode (binom (i+j) i)) ≐
      multiply (expRatio p d i) (expRatio p v j) := by
  have shift := exp_ratio_shift p (d+v) d (i+j) hp (le_add_right _ _)
  refine (multiply_congr shift.eqSymm (.eqRefl _)).eqTrans ?_
  refine (multiply_associative _ _ _).eqTrans (Prf.eqTrans ?_ (bin_ratio _ _ _ _ _ hp))
  refine multiply_congr (.eqRefl _) ((natCode_multiply _ _).eqTrans (natCode_congr ?_))
  exact (mul_comm _ _).eqTrans (congrMul (.eqRefl _) (congrAp2 powF (add_monus' _ _) (.eqRefl _)))

theorem weight_product (p k i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (weight p k ((i+j)+(i+j)) (i+j) * binom (i+j) i) (pw p k) ≐
      rem (weight p k (i+i) i * weight p k (j+j) j) (pw p k) := by
  have e := exp_ratio_product p (i+i) (j+j) i j hp
  have sum : Γ ⊢[PRAAx] (i+i)+(j+j) ≐ (i+j)+(i+j) := by ipra_ring
  ipra_rw [sum] at e using [subst_expRatio,RationalArithmetic.subst_multiply]
  exact bin_residue _ _ _ _ _ _ hp (exp_ratio_integral p _ (i+j) hp (le_refl _))
    (exp_ratio_integral p _ i hp (le_refl _)) (exp_ratio_integral p _ j hp (le_refl _)) e

#print axioms exp_ratio_product
#print axioms weight_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
