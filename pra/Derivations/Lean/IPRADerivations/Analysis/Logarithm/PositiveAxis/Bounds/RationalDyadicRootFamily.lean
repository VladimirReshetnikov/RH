import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalDyadicRootCap
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductNormalization
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.WeightedProductRatio

/-! # Dyadic radii for every factor of a nonzero rational product

The first variable selects the factor and the second carries the
original parameter. A single degree determines all the radii. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProductNormalization

open_ipra
open RationalFiniteProduct (product)
open RationalLogarithmRate (rootCapTop rootCapBottom dyadic_root_cap)
open RationalPrimeValuation (nonzero)
open RationalProductValues (regular regular_of_product)

variable {Γ : List (Fm PTm 1)}

def rootT (f : PTm 2) (e : PTm 1) := rootCapTop f (Syn.shift e)

def rootB (f : PTm 2) (e : PTm 1) := rootCapBottom f (Syn.shift e)

theorem root_ratios (f : PTm 2) (e N : PTm 1) (he : Γ ⊢[PRAAx] le one e)
    (hn : Γ ⊢[PRAAx] nonzero (product f N (var 0))) :
    Γ ⊢[PRAAx] positiveRatios (rootT f e) (rootB f e) N (var 0) ⋏
      factorCaps f (rootT f e) (rootB f e) e N (var 0) := by
  have live := regular_of_product hn
  unfold regular at live
  unfold positiveRatios factorCaps
  simp only [inst2_shift_var] at live ⊢
  refine .andI ?_ ?_
  · ipra_enter [_hi]
    exact .andI (pw_one_le Common.one_le_two _) (pw_one_le Common.one_le_two _)
  · ipra_enter [hi] with [he]
    exact (dyadic_root_cap f (Syn.shift e) (live.allOpen.wk.impE hi) he).andE₂.andE₂.andE₁

#print axioms root_ratios

end LeanProofs.IPRA.Analysis.RationalProductNormalization
