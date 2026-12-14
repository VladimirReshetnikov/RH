import IPRADerivations.Algebra.DividedPowers.DescendedSepticThetaTest
import IPRADerivations.Algebra.DividedPowers.DescendedSepticScalars
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # The denominator factor at the prime seven

With 2w−1 = −ρ the linear coefficient of P equals ρ(w−1).
The other two positive coefficients are −ρ. This gives a
factorization after evaluation at any argument. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open RationalMap

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem descended_derivative_factor (x P ρ : PTm n) (w : Carrier c)
    (hw : w ^ 2 + 2 = w)
    (speed : 2 * w - 1 = -constantTable c ρ)
    (hP : ∀ j, j ≤ 3 → rowValue c P j = descendedRowP w j) :
    ∃ U, ofTable c (evalTable c.q c.F c.R c.S (succ one) (succ c.N) x
      (polyDerivative c.q c.F (succ (succ one)) P)) = constantTable c ρ * U := by
  let t := ofTable c x
  have factor : w + 3 = constantTable c ρ * (w - 1) := by
    linear_combination 2 * hw - (w - 1) * speed
  refine ⟨w - 1 - 2 * t - 3 * t ^ 2, (of_table_descendedP c x P w hP).2.1.trans ?_⟩
  unfold descendedPx
  rw [factor,speed]
  unfold t
  ring

#print axioms descended_derivative_factor

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
