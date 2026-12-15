import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteAlgebra.ExactDivision

/-! Recover a normalized coefficient vector by scaling its exact coordinate quotients.
No invertibility assumption on the divisor modulo q is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open Coefficients
open CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_quotient (q F m A : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (norm : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (divisible : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      dvd (Syn.shift m) (entry (Syn.shift A) (var 0)))) :
    Γ ⊢[PRAAx] coeffScale q F m (quotientVector m F A) ≐ A := by
  rw [coordinate_scale] at norm ⊢
  exact exact_vector_quotient q F m A hm norm divisible

#print axioms exact_quotient

end LeanProofs.IPRA.Algebra.FiniteSeries
