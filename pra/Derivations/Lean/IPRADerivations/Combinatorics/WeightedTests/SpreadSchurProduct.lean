import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurLevel

/-! # Combine direct and inverse estimates without square roots

Each denominator uses half the even exponent on the same minor.
The two row indices may differ. Their product gives the index
of the term in the final estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {M b j k f h d v A B U V I J m R D : PTm n}

variable {X : PTm n}

def massBound (M b j k f X d U I A : PTm n) :=
  le (pw M (two*j*(k*f))*pw X (quo k two)*A)
    (U*d*pw (pw b (num 13)) (j*(k*f))*pw I k)

ipra_subst massBound

theorem mass_product
    (even : Γ ⊢[PRAAx] k ≐ two*quo k two)
    (direct : Γ ⊢[PRAAx] massBound M b j k f X d U I A)
    (inverse : Γ ⊢[PRAAx] massBound M b j k f X d V J B) :
    Γ ⊢[PRAAx] le (pw M (two*j*(k*f))*pw (pw M (two*j*f)*X) k*(A*B))
      (d*d*pw (pw b (num 13)) (two*j*(k*f))*(U*V)*pw (I*J) k) := by
  have minors : Γ ⊢[PRAAx] pw X (quo k two)*pw X (quo k two) ≐ pw X k := by
    refine Prf.eqTrans (t := pw X (two*quo k two)) ?_ (by ipra_rw [← even])
    ipra_pow_eq
  unfold massBound at direct inverse
  refine le_congr ?_ (by ipra_pow_eq) (Common.mul_le_mul direct inverse)
  refine Prf.eqTrans (t := pw M (two*j*(k*f))*pw M (two*j*(k*f))*
    (pw X (quo k two)*pw X (quo k two))*(A*B)) (by ipra_ring) ?_
  ipra_rw [minors]
  ipra_pow_eq

#print axioms mass_product

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
