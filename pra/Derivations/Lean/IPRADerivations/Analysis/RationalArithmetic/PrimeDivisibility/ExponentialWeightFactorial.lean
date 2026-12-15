import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightShift
import IPRADerivations.Combinatorics.FactorialEven
import IPRADerivations.Combinatorics.FactorialValuationBound

/-! # Factorial cancellation and divisibility of the cleared exponential weights

At index i the weight represents p^i/i!. Prove the factorial and
even-index identities over the rationals before reducing. At positive
indices the strict bound on the valuation of i! leaves a factor p. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.ExponentialScalar

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open ExponentialScales (factorialCost subst_factorialCost)
open RationalPrimeDivisibility
open RationalNaturalFractions (scale_fraction)
open LeanProofs.IPRA.Combinatorics.FactorialValuationBound (factorial_valuation_lt)
open Primes (prime)
open Products (fact)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_represents)
open LeanProofs.IPRA.Combinatorics.FactorialEven (fact_even)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_factorial (p i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p (i+i) i) (natCode (fact i)) ≐ natCode (pw p i) := by
  have hd := divisor_positive p i hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (normalize_well_formed _ _ (le_refl one)) (normalize_preserves_value _ _ hd)
    (natCode_represents _) hd (le_refl one) ?_
  unfold divisor
  ipra_lc 𝔞 (fact i) * natEq (pw_add p i i)

theorem weight_factorial (p k i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (weight p k (i+i) i * fact i) (pw p k) ≐ rem (pw p i) (pw p k) := by
  have prod := multiply_natural (fact i) hp
    (scalar_residue p k _ hp (exp_ratio_integral p (i+i) i hp (le_refl _)))
  have eq := agree_congr (exp_ratio_factorial p i hp) (.eqRefl _) prod
  exact (residues hp (q_agree_embed hp eq)).eqSymm

#print axioms exp_ratio_factorial
#print axioms weight_factorial

def weightQuotient (p k j : PTm n) :=
  pw p (pred (monus (j+j) (factorialCost p j))) * weight p k (factorialCost p j) j
ipra_subst weightQuotient [pw,subst_factorialCost,subst_weight]

theorem weight_factor (p k j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le one j) :
    Γ ⊢[PRAAx] rem (weight p k (j+j) j) (pw p k) ≐ rem (p * weightQuotient p k j) (pw p k) := by
  let c := factorialCost p j
  have low : Γ ⊢[PRAAx] lt c (j+j) :=
    le_congr (by unfold c factorialCost; ipra_ring) (.eqRefl _)
      (Common.add_le_add (le_refl j) (factorial_valuation_lt p j hp hj))
  have big := scalar_residue p k _ hp (exp_ratio_integral p (j+j) j hp (le_refl _))
  have small := scalar_residue p k _ hp (correction_integral p j hp)
  have scaled := multiply_natural (pw p (monus (j+j) c)) hp small
  have right := agree_congr (exp_ratio_shift p (j+j) c j hp (le_of_lt low)) (natCode_congr (mul_comm _ _)) scaled
  refine (residues hp
    (q_agree_embed hp (agree_chain hp (reverse_agreement hp big) right))).eqTrans ?_
  have pos := Common.pos_of_one_le (Common.one_le_monus_of_lt _ _ low)
  have split := (congrAp2 powF pos (.eqRefl p)).eqTrans (pw_succ _ _)
  refine congrAp2 remF ((congrMul split (.eqRefl _)).eqTrans ?_) (.eqRefl _)
  unfold weightQuotient weight c
  ipra_ring

#print axioms weight_factor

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
  have a := multiply_natural U hp
    (scalar_residue p k _ hp (exp_ratio_integral p _ (j+j) hp (le_refl _)))
  have b := multiply_natural (pw p j) hp
    (scalar_residue p k _ hp (exp_ratio_integral p _ j hp (le_refl _)))
  exact residues hp (q_agree_embed hp (agree_chain hp
    (reverse_agreement hp (agree_congr (exp_ratio_even p j hp) (.eqRefl _) a)) b))

#print axioms exp_ratio_even
#print axioms weight_even

end LeanProofs.IPRA.Analysis.ExponentialScalar
