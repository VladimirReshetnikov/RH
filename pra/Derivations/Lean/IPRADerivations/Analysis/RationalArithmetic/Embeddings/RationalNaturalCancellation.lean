import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar
import IPRADerivations.Core.Chain

/-! # Clearing a positive natural denominator in equalities of rational codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNaturalFractions

open_ipra
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq recode_eq_of_rationalEq)
open RationalIntegerNormalization (normalize integerCode normalize_integer)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D X Y : PTm n}

theorem clear_normalize (z : ZT n) (hd : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply (natCode D) (normalize z D) ≐ integerCode z := by
  refine ipra_chain [RationalAlgebra.multiply_commutative _ _,
    ← multiply_normalized_nat z _ D hd, normalize_integer _ _ D hd ?_]
  ipra_lc

theorem cancel_natCode (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] wellFormed X) (hy : Γ ⊢[PRAAx] wellFormed Y)
    (h : Γ ⊢[PRAAx] multiply (natCode D) X ≐ multiply (natCode D) Y) :
    Γ ⊢[PRAAx] X ≐ Y := by
  have eq := RationalJacobiScalar.cancel_left
    (RationalNonzero.nonzero_fraction_of_pos hd (le_refl one)) (rationalEq_of_eq h)
  exact ipra_chain [← normalize_fixed_point X hx, recode_eq_of_rationalEq eq,
    normalize_fixed_point Y hy]

#print axioms clear_normalize
#print axioms cancel_natCode

end LeanProofs.IPRA.Analysis.RationalNaturalFractions
