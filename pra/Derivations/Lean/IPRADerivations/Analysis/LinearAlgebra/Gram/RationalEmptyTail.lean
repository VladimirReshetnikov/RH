import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonGain
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDiscriminantBounds
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramFactors
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalOrthogonalDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Removing an empty complementary determinant

Every square matrix of size zero is orthogonal. Its absolute
determinant is one, so the two factors in the cleared bound agree
even for a fraction written with a nontrivial denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges (splitBound)
open GaussianRationalL1 (scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode_represents)
open RationalArgmin (eq_le)
open RationalDivision (rationalEq_symm)
open RationalGramFactors (disc)
open RationalOrthogonalBasis (matEq_zero_rows)
open RationalOrthogonalDeterminant (abs_det)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H X b m D G T z I τ : PTm n}

theorem empty_magnitude (A : PTm n) (size : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] magnitude (determinant A m) ≐ denominatorOf (determinant A m) := by
  ipra_rw [size] using [subst_magnitude,subst_denominatorOf,subst_determinant]
  let x := determinant A zero
  have eq := abs_det (Γ := Γ) A zero (matEq_zero_rows _ _ zero)
  have v := scalar_abs_represents x _ _ (represents_self (Γ := Γ) x)
  have unit := natCode_represents (Γ := Γ) one
  have hi := comparison_to_cleared _ _ _ _ _ _ v unit (eq_le eq)
  have lo := comparison_to_cleared _ _ _ _ _ _ unit v (eq_le (rationalEq_symm eq))
  exact le_antisymm (le_congr (one_mul _) (one_mul _) hi)
    (le_congr (Common.mul_one_right _) (Common.mul_one_right _) lo)

theorem empty_tail
    (h : Γ ⊢[PRAAx] splitBound D G T z I τ (magnitude (disc H X b m)) (denominatorOf (disc H X b m)))
    (size : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] commonBound D G T z I τ := by
  have eq : Γ ⊢[PRAAx] magnitude (disc H X b m) ≐ denominatorOf (disc H X b m) :=
    empty_magnitude _ size
  apply Common.mul_cancel_le h.andE₁
  exact le_congr ((congrMul (.eqRefl _) eq).eqTrans (by ipra_ring)) (by ipra_ring) h.andE₂

#print axioms empty_magnitude
#print axioms empty_tail

end LeanProofs.IPRA.Analysis.PairedDiscriminants
