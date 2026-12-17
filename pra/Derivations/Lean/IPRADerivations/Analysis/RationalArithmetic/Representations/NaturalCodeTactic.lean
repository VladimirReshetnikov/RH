import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Polynomial identities on canonical rational codes of integers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.NaturalCodeTactic

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalRepresentations (represents_add represents_multiply represents_negative)
open RationalNormalForm (normalize_well_formed)
open RationalAlgebra (positive_product)
open RationalArithmetic (add_guard multiply_guard negative_guard add multiply negative)

/-- Prove literal equality of rational codes built from `natCode`, `add`,
`multiply` and `negative`. Keep the arithmetic operations opaque during
rule selection so that the primitive recursive definitions stay folded. -/
macro "ipra_natcode" : tactic => `(tactic| (
  apply RationalFiniteSum.canonical_equal
  iterate 2
    first
    | with_reducible exact add_guard _ _
    | with_reducible exact multiply_guard _ _
    | with_reducible exact negative_guard _
    | exact normalize_well_formed _ _ (le_refl one)
  iterate 2
    focus
      repeat' first
        | with_reducible apply represents_add
        | with_reducible apply represents_multiply
        | with_reducible apply represents_negative
        | exact natCode_represents _
  iterate 2
    focus repeat' first | exact le_refl one | apply positive_product
  ipra_lc))

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem double (x : PTm n) :
    Γ ⊢[PRAAx] add (natCode x) (natCode x) ≐ natCode (two*x) := by
  ipra_natcode

theorem negative_square (x : PTm n) :
    Γ ⊢[PRAAx] multiply (negative (natCode x)) (negative (natCode x)) ≐ natCode (x*x) := by
  ipra_natcode

#print axioms double
#print axioms negative_square

end LeanProofs.IPRA.Analysis.NaturalCodeTactic
