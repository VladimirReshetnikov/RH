import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeight

/-! Change the clearing exponent at fixed residue precision.

The rational identity comes first. At a degree j large enough for
the m-th denominator, both ratios are integral at p and we may
transfer the identity to residues by multiplying by a natural. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.ExponentialScalar

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open RationalPrimeDivisibility
open RationalNaturalFractions (scale_fraction)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative multiply_associative multiply_congr)
open RationalIntegerNormalization (subst_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_shift (p d j m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] multiply (expRatio p j m) (natCode (pw p (monus d j))) ≐ expRatio p d m := by
  refine (multiply_commutative _ _).eqTrans ?_
  refine (scale_fraction _ _ _ (divisor_positive p m hp)).eqSymm.eqTrans ?_
  have factor := (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans (pw_add p j (monus d j))
  have eq : Γ ⊢[PRAAx] pw p (monus d j) * (pw p j * one) ≐ pw p d * one := by
    ipra_rw [factor]
    ipra_ring
  unfold expRatio
  ipra_rw [eq] using [subst_normalize,ZT.subst_ofNat]

theorem weight_shift (p k d j m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    Γ ⊢[PRAAx] rem (weight p k d m) (pw p k) ≐
      rem (pw p (monus d j) * weight p k j m) (pw p k) := by
  have big := scalar_residue p k _ hp (exp_ratio_integral p d m hp (le_trans hm hj))
  have small := scalar_residue p k _ hp (exp_ratio_integral p j m hp hm)
  have scaled := multiply_natural (pw p (monus d j)) hp small
  have right := agree_congr (exp_ratio_shift p d j m hp hj) (natCode_congr (mul_comm _ _)) scaled
  exact residues hp
    (q_agree_embed hp (agree_chain hp (reverse_agreement hp big) right))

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

#print axioms exp_ratio_shift
#print axioms weight_shift

end LeanProofs.IPRA.Analysis.ExponentialScalar
