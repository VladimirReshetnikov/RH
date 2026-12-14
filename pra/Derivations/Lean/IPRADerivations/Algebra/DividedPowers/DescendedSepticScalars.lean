import IPRADerivations.Algebra.DividedPowers.TableHalving

/-! # Two explicit coefficients for the descended degree-seven map

Write w = (1−ρ)/2 and H = (1−w)/2. In the table ring the
square ρ² = −7 gives the quadratic equation of w. The
theta constant becomes −4ρH. No extension of the coefficient
ring is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def septicWeight (q F R S ρ : PTm n) :=
  halfComplement q F R S (halfComplement q F R S ρ)
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicWeight [subst_halfComplement]

theorem descended_scalar_equations (ρ : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (sq : constantTable c ρ ^ 2 = -7) :
    let w := constantTable c (halfComplement c.q c.F c.R c.S ρ)
    let H := constantTable c (septicWeight c.q c.F c.R c.S ρ)
    w ^ 2 + 2 = w ∧ 2 * w - 1 = -constantTable c ρ ∧
      -(4 * constantTable c ρ * H) = 6 + 2 * w := by
  intro w H
  let r := constantTable c ρ
  have hw : 2 * w = 1 - r := table_half_complement c odd ρ
  have hH : 2 * H = 1 - w := table_half_complement c odd _
  have rel : w ^ 2 + 2 = w := by
    apply table_two_cancel c odd
    apply table_two_cancel c odd
    change r ^ 2 = -7 at sq
    linear_combination (2 * w - 1 - r) * hw + sq
  refine ⟨rel, by rw [hw]; unfold r; ring, ?_⟩
  change -(4 * r * H) = 6 + 2 * w
  linear_combination -2 * r * hH - 2 * (1 - w) * hw - 4 * rel

theorem descended_scalar_curve (ρ a : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (eq : 2 * constantTable c a ^ 2 = 15 - 3 * constantTable c ρ) :
    constantTable c a ^ 2 = 6 + 3 * constantTable c (halfComplement c.q c.F c.R c.S ρ) := by
  apply table_two_cancel c odd
  linear_combination eq - 3 * table_half_complement c odd ρ

#print axioms descended_scalar_equations
#print axioms descended_scalar_curve

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
