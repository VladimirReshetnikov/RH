import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Core.LogicTactics

/-! # A square that reverses a strict rational comparison

A nonzero square can be cancelled from both sides of the weak
inequality. Well-formedness converts the remaining zero case to
equality of the rational codes. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.Analysis.RationalSquareCancellation

open_ipra
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalDivision (multiply_one_left multiply_eq_zero_right)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalNonzero (nonzero_or_rationalEq_zero)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalOrderLaws (cancel_positive_rationalLE positive_square_of_nonzero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x C A M : PTm n}

theorem zero_of_square_comparison
    (h : Γ ⊢[PRAAx] rationalLE (multiply (multiply x x) C) (multiply (multiply x x) M))
    (strict : Γ ⊢[PRAAx] neg (rationalLE C M)) (wf : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] x ≐ scalarZero := by
  ipra_rcases nonzero_or_rationalEq_zero x as hx | hz with [h,strict,wf]
  · exact .botE _ (strict.impE (cancel_positive_rationalLE (positive_square_of_nonzero hx) h))
  · exact ipra_chain [← normalize_fixed_point x wf, ← multiply_one_left x,
      multiply_eq_zero_right (a := scalarOne) hz]

theorem zero_of_four
    (h : Γ ⊢[PRAAx] rationalLE (multiply (multiply x x) (multiply (natCode (num 4)) A))
      (multiply (multiply x x) M))
    (strict : Γ ⊢[PRAAx] neg (rationalLE (multiply (natCode (num 4)) A) M))
    (wf : Γ ⊢[PRAAx] wellFormed x) : Γ ⊢[PRAAx] x ≐ scalarZero :=
  zero_of_square_comparison h strict wf

#print axioms zero_of_square_comparison
#print axioms zero_of_four

end LeanProofs.IPRA.Analysis.RationalSquareCancellation
