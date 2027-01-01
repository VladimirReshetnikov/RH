import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRowProfile
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingExponential
import IPRADerivations.Combinatorics.Multinomial.MonomialBound

/-! # The factorial product is unchanged by adding empty rows

The dimension of a matrix block can exceed every column height.
Above the height bound, each group has row length zero and contributes
a factor of 0! = 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (heights subst_heights)
open LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound (factorials_at)
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers (mass cell_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (lt_bit_zero_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N M i : PTm n}

theorem groupRow_zero (g : PTm 2) (y j : PTm n) (hN : Γ ⊢[PRAAx] heights D d N)
    (hi : Γ ⊢[PRAAx] le N i) :
    Γ ⊢[PRAAx] groupRow g D d y j i ≐ zero := by
  unfold groupRow mass
  ipra_sum_zero [hk] with [hN,hi] using [subst_heights]
  refine (cell_at _ _ _ _ _ _).eqTrans (mul_eq_zero_of_right ?_)
  exact (rowBit_at _ _ _).eqTrans (lt_bit_zero_of_le (le_trans (height_le hN hk) hi))

theorem groupFactorial_stable (g : PTm 2) (y j : PTm n) (hN : Γ ⊢[PRAAx] heights D d N)
    (hM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] groupFactorial g D d M y j ≐ groupFactorial g D d N y j := by
  unfold groupFactorial
  refine (prod_split_of_le _ hM).eqTrans
    ((congrMul (.eqRefl _) ?_).eqTrans (Common.mul_one_right _))
  ipra_prod_one [_hi] with [hN] using [subst_heights]
  refine (inst2_offB_pair _ _ _ _).eqTrans ((factorials_at _ _ _).eqTrans ?_)
  exact (congrAp2 factF ((groupRow_at _ _ _ _ _ _).eqTrans
    (groupRow_zero _ _ _ hN (le_add_right _ _))) (.eqRefl _)).eqTrans (fact_zero _)

theorem rowFactor_stable (g : PTm 2) (K y : PTm n) (hN : Γ ⊢[PRAAx] heights D d N)
    (hM : Γ ⊢[PRAAx] le N M) :
    Γ ⊢[PRAAx] rowFactor g D d K M y ≐ rowFactor g D d K N y := by
  unfold rowFactor
  ipra_prod_congr [_hj] with [hN,hM] using [subst_heights,subst_groupParameters]
  exact (groupFactorials_at _ _ _ _ _ _).eqTrans ((groupFactorial_stable _ _ _ hN hM).eqTrans
    (groupFactorials_at _ _ _ _ _ _).eqSymm)

#print axioms groupRow_zero
#print axioms groupFactorial_stable
#print axioms rowFactor_stable

end LeanProofs.IPRA.Analysis.GaussianFillingAction
