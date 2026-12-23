import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.DividedPowers.SquarePerturbation
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter

/-! # Inverting a square root of a negative scalar in a table ring -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def negativeRootInverse (q F j z : PTm n) :=
  coeffScale q F (pred q) (coeffScale q F j z)

omit [Coefficients] in
ipra_subst negativeRootInverse [subst_coeffScale]

variable [ModularCoefficients]

theorem negative_root_inverse (c : TableContext Γ) (z δ j : PTm n)
    (sq : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S z z ≐
      coeffScale c.q c.F (pred c.q) (coeffScalar c.q c.F c.R c.S δ))
    (inv : Γ ⊢[PRAAx] rem (j*δ) c.q ≐ one) :
    constantTable c (negativeRootInverse c.q c.F j z) * constantTable c z = 1 := by
  unfold negativeRootInverse
  rw [constant_negative_scale, constant_table_scale, neg_mul, _root_.mul_assoc,
    ← constant_table_mul, constant_table_congr c sq, constant_negative_scale, mul_neg, neg_neg]
  exact (_root_.mul_comm _ _).trans (table_scalar_inverse c δ j inv)

#print axioms negative_root_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
