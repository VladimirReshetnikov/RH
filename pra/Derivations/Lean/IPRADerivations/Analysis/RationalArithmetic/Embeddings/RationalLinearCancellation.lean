import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # Cancelling zero terms in rational linear identities

Only the term recovered from the equation must already be normalized.
Multiplication always produces a canonical code. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalLinearCancellation

open_ipra
open RationalAlgebra (add_congr)
open RationalArithmetic (add multiply multiply_guard)
open RationalDivision (add_zero_left multiply_zero_right multiply_eq_zero_right
  multiply_one_left rationalEq_of_eq)
open RationalGaussianEmbedding (scalarOne scalarZero)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalPrimeValuation (nonzero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G C H K Y X Z : PTm n}

private theorem drop_zero (hg : Γ ⊢[PRAAx] G ≐ scalarZero)
    (wf : Γ ⊢[PRAAx] wellFormed Z) : Γ ⊢[PRAAx] add G Z ≐ Z :=
  ipra_chain [add_congr hg (.eqRefl Z), add_zero_left Z, normalize_fixed_point Z wf]

theorem zero_of_sum_eq_mul (h : Γ ⊢[PRAAx] add G (multiply C H) ≐ multiply K Y)
    (hg : Γ ⊢[PRAAx] G ≐ scalarZero) (hh : Γ ⊢[PRAAx] H ≐ scalarZero)
    (wf : Γ ⊢[PRAAx] wellFormed Y) (nz : Γ ⊢[PRAAx] nonzero K) :
    Γ ⊢[PRAAx] Y ≐ scalarZero := by
  have eq : Γ ⊢[PRAAx] multiply K Y ≐ multiply K scalarZero :=
    ipra_chain [← h, drop_zero hg (multiply_guard C H),
      multiply_eq_zero_right (rationalEq_of_eq hh), ← multiply_zero_right K]
  have zero := RationalJacobiScalar.cancel_left nz (rationalEq_of_eq eq)
  exact ipra_chain [← normalize_fixed_point Y wf, ← multiply_one_left Y,
    multiply_eq_zero_right (a := scalarOne) zero]

theorem zero_of_sum_eq_double (h : Γ ⊢[PRAAx] add G (multiply C H) ≐ multiply (natCode two) Y)
    (hg : Γ ⊢[PRAAx] G ≐ scalarZero) (hh : Γ ⊢[PRAAx] H ≐ scalarZero)
    (wf : Γ ⊢[PRAAx] wellFormed Y) :
    Γ ⊢[PRAAx] Y ≐ scalarZero :=
  zero_of_sum_eq_mul h hg hh wf
    (RationalNonzero.nonzero_fraction_of_pos Common.one_le_two (le_refl one))

theorem eq_mul_of_sum_eq_sum (h : Γ ⊢[PRAAx] add G (multiply C X) ≐ add Y Z)
    (hg : Γ ⊢[PRAAx] G ≐ scalarZero) (hy : Γ ⊢[PRAAx] Y ≐ scalarZero)
    (wf : Γ ⊢[PRAAx] wellFormed Z) :
    Γ ⊢[PRAAx] Z ≐ multiply C X :=
  ipra_chain [← drop_zero hy wf, ← h, drop_zero hg (multiply_guard C X)]

#print axioms zero_of_sum_eq_mul
#print axioms zero_of_sum_eq_double
#print axioms eq_mul_of_sum_eq_sum

end LeanProofs.IPRA.Analysis.RationalLinearCancellation
