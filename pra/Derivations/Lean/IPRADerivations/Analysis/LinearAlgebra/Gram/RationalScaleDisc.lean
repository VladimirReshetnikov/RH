import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds

/-! # Clearing a squared volume identity

Use the two displayed products as fractions directly. This keeps
the identity valid even when one of the determinants vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq denominator_positive eq_le)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_symm)
open RationalSupMetric (denominatorOf)
open private product_represents from
  IPRADerivations.Analysis.RationalArithmetic.Representations.RationalSplitFractions

variable {n : ℕ} {Γ : List (Fm PTm n)} {J D E δ : PTm n}

theorem cleared_volume
    (eq : Γ ⊢[PRAAx] rationalEq (multiply (multiply (scalarAbs J) (scalarAbs J)) (scalarAbs D))
      (multiply (multiply (natCode δ) (natCode δ)) (scalarAbs E))) :
    Γ ⊢[PRAAx] pw (magnitude J) two * magnitude D * denominatorOf E ≐
      pw δ two * magnitude E * (pw (denominatorOf J) two * denominatorOf D) := by
  have left := product_represents (Γ := Γ) (magnitude J) (magnitude J) (magnitude D)
    (denominator_positive J) (denominator_positive J) (denominator_positive D)
  have right := product_represents (Γ := Γ) δ δ (magnitude E)
    (le_refl one) (le_refl one) (denominator_positive E)
  have lo := comparison_to_cleared _ _ _ _ _ _ left right (eq_le eq)
  have hi := comparison_to_cleared _ _ _ _ _ _ right left (eq_le (rationalEq_symm eq))
  have clear := le_antisymm (le_congr (mul_comm _ _) (.eqRefl _) lo)
    (le_congr (mul_comm _ _) (.eqRefl _) hi)
  ipra_rw [Common.pw_two (magnitude J),Common.pw_two (denominatorOf J),Common.pw_two δ]
  exact (congrMul (.eqRefl _) (show Γ ⊢[PRAAx] denominatorOf E ≐ one*one*denominatorOf E by
    ipra_ring)).eqTrans clear

#print axioms cleared_volume

end LeanProofs.IPRA.Analysis.RationalMetricGraph
