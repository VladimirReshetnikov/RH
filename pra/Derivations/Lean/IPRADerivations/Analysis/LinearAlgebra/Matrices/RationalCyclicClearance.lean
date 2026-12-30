import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder

/-! # Removing a common square from a cyclic product estimate -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalMetric (bounded comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq rationalLE reflexive transitive denominator_positive)
open RationalArithmetic (multiply)
open RationalDividedPowers (distributed)
open RationalDivision (divide positive positive_nonzero positive_represents multiply_divide_cancel
  rationalEq_of_eq rationalEq_recode rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (embed bounded_embed_iff)
open RationalOrderLaws (positive_square_of_nonzero positive_mul positive_reciprocal positive_nonneg
  cancel_positive_rationalLE rationalLE_of_rationalEq rationalLE_mul_nonneg)
open RationalPowerOrder (positive_power rational_power_monotone)
open RationalPrimeValuation (nonzero)
open RationalRepresentationOrder (positive_natCode_of_pos)
open RationalScalarPowerGaussianEmbedding (rational_power_representation)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c g k f r : PTm n}

private theorem four_power_positive (f : PTm n) :
    Γ ⊢[PRAAx] positive (natCode (pw (two+two) f)) :=
  positive_natCode_of_pos (pw_one_le (le_trans Common.one_le_two (le_add_right two two)) f)

theorem divide_cyclic_power (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] nonzero c)
    (hg : Γ ⊢[PRAAx] positive g)
    (h : Γ ⊢[PRAAx] rationalLE g
      (scalarPower (multiply (multiply c c) (bound (natCode one) f)) r)) :
    let q := divide g (scalarPower (multiply c c) r)
    Γ ⊢[PRAAx] positive q ⋏ rationalLE q (scalarPower (bound (natCode k) f) r) := by
  intro q
  let d := scalarPower (multiply c c) r
  have hd := positive_power (multiply c c) r (positive_square_of_nonzero hc)
  have cancel : Γ ⊢[PRAAx] rationalEq (multiply d q) g :=
    rationalEq_trans (rationalEq_of_eq ((multiply_commutative d q).eqTrans
      (multiply_divide_cancel g d (positive_nonzero hd)))) (rationalEq_recode g)
  have first := cancel_positive_rationalLE hd (rationalLE_of_rationalEq (rationalEq_symm cancel)
    (rationalEq_of_eq (distributed (multiply c c) (bound (natCode one) f) r)) h)
  have unit := positive_natCode_of_pos (Γ := Γ) (le_refl one)
  have four := four_power_positive (Γ := Γ) f
  have mono : Γ ⊢[PRAAx] rationalLE (bound (natCode one) f) (bound (natCode k) f) :=
    rationalLE_mul_nonneg (positive_nonneg unit) (positive_nonneg four)
      (natCode_order one k hk) (reflexive _)
  exact .andI (positive_mul hg (positive_reciprocal hd)) (transitive first
    (rational_power_monotone (positive_nonneg (positive_mul unit four)) mono r))

theorem divide_cyclic_power_bound (hk : Γ ⊢[PRAAx] le one k) (hc : Γ ⊢[PRAAx] nonzero c)
    (hg : Γ ⊢[PRAAx] positive g)
    (h : Γ ⊢[PRAAx] rationalLE g
      (scalarPower (multiply (multiply c c) (bound (natCode one) f)) r)) :
    let q := divide g (scalarPower (multiply c c) r)
    let cap := bound (natCode k) f
    Γ ⊢[PRAAx] bounded (embed q) (pw (zabs (numeratorOf cap)) r) (pw (denominatorOf cap) r) := by
  intro q cap
  have result := divide_cyclic_power hk hc hg h
  have pos : Γ ⊢[PRAAx] positive cap :=
    positive_mul (positive_natCode_of_pos hk) (four_power_positive f)
  have rep := rational_power_representation cap _ _ r (positive_represents pos)
  apply (bounded_embed_iff q _ (pw_one_le (denominator_positive cap) r)).iffMpr
  exact le_congr (mul_comm _ _) (.eqRefl _)
    (comparison_to_cleared _ _ _ _ _ _ (positive_represents result.andE₁) rep result.andE₂)

#print axioms divide_cyclic_power
#print axioms divide_cyclic_power_bound

end LeanProofs.IPRA.Analysis.RationalCyclicAction
