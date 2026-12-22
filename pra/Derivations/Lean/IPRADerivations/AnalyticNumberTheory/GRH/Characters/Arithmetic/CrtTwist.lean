import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtProductSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quadratic.QuadraticOrthogonality

/-!
# Mean zero for the twisted quadratic tables

The CRT fiber sum in `ModularArithmetic/CrtProductSum` transports the
positive and negative parts separately. Their complete sums are both
`half d` by quadratic orthogonality.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra

variable {k : Nat} {Γ : List (Fm PTm k)}

section Twist

variable {Q d g : PTm k} (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (hp : Γ ⊢[PRAAx] Primes.prime d)
  (hodd : Γ ⊢[PRAAx] par d ≐ one) (hc : Γ ⊢[PRAAx] gcd Q d ≐ one) (hg : Γ ⊢[PRAAx] lt g Q)
include hQ hp hodd hc hg

/-- `Σ_{n<Qd} [n mod Q = g] · χp(n mod d) = h` for an odd prime `d = 2h + 1` coprime to `Q`, `g < Q`. -/
theorem twist_mean_pos :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadP)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐ half d :=
  (crt_fiber_sum quadP d hQ (prime_eq_succ_pred hp) hc hg).eqTrans (quad_orth_pos hp hodd)

/-- `Σ_{n<Qd} [n mod Q = g] · χm(n mod d) = h`. -/
theorem twist_mean_neg :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadM)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐ half d :=
  (crt_fiber_sum quadM d hQ (prime_eq_succ_pred hp) hc hg).eqTrans (quad_orth_neg hp hodd)

/-- Over each residue class `g` modulo `Q`, the twisted character table
`n ↦ χ(n mod d)` has mean zero, i.e. its positive and negative parts have equal sums. -/
theorem twist_mean_zero :
    Γ ⊢[PRAAx] ap2 (sumF (twistB quadP)) (Q * d) (pairT (pairT Q d) (pairT g d)) ≐
      ap2 (sumF (twistB quadM)) (Q * d) (pairT (pairT Q d) (pairT g d)) :=
  (twist_mean_pos hQ hp hodd hc hg).eqTrans (twist_mean_neg hQ hp hodd hc hg).eqSymm

end Twist

#print axioms twist_mean_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
