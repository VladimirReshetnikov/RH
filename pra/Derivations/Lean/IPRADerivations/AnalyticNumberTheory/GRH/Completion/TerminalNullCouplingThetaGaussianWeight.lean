import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorialWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightShift
import IPRADerivations.Combinatorics.FactorialEven

/-! # Even weights for the Gaussian

In the rational numbers multiply p^(2j)/(2j)! by the odd
product and 2^j before taking residues. This removes the
extra factors in (2j)! without cancelling a nonunit in the
coefficient ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open TerminalJetExponential (divisor divisor_positive)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open LeanProofs.IPRA.Combinatorics.FactorialEven (fact_even)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_even (p j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let U := ap2 (prodF (succ (var 0 + var 0))) j zero * pw two j
    Γ ⊢[PRAAx] multiply (expRatio p ((j+j)+(j+j)) (j+j)) (natCode U) ≐
      multiply (expRatio p (j+j) j) (natCode (pw p j)) := by
  intro U
  have h₁ := divisor_positive p (j+j) hp
  have h₂ := divisor_positive p j hp
  have split : Γ ⊢[PRAAx] divisor p (j+j) ≐ pw p j * U * divisor p j := by
    unfold divisor
    ipra_rw [pw_add,fact_even]
    unfold U
    ipra_ring
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ h₁).eqSymm.eqTrans ?_)
  refine Prf.eqTrans ?_ ((scale_fraction _ _ _ h₂).eqTrans (multiply_commutative _ _))
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ h₁)
    (normalize_well_formed _ _ h₂) (normalize_preserves_value _ _ h₁)
    (normalize_preserves_value _ _ h₂) h₁ h₂ ?_
  have eq : Γ ⊢[PRAAx] U * (pw p ((j+j)+(j+j)) * one) * divisor p j ≐
      pw p j * (pw p (j+j) * one) * divisor p (j+j) := by
    ipra_rw [split,pw_add p (j+j) (j+j),pw_add p j j]
    ipra_ring
  ipra_lc natEq eq

theorem weight_even (p k j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let U := ap2 (prodF (succ (var 0 + var 0))) j zero * pw two j
    Γ ⊢[PRAAx] rem (weight p k ((j+j)+(j+j)) (j+j) * U) (pw p k) ≐
      rem (weight p k (j+j) j * pw p j) (pw p k) := by
  intro U
  have a := VectorJet.multiply_natural U hp
    (scalar_residue p k _ hp (exp_ratio_integral p _ (j+j) hp (le_refl _)))
  have b := VectorJet.multiply_natural (pw p j) hp
    (scalar_residue p k _ hp (exp_ratio_integral p _ j hp (le_refl _)))
  exact SourceEvaluation.residues hp (q_agree_embed hp (agree_chain hp
    (VectorJet.reverse_agreement hp (agree_congr (exp_ratio_even p j hp) (.eqRefl _) a)) b))

#print axioms exp_ratio_even
#print axioms weight_even

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
