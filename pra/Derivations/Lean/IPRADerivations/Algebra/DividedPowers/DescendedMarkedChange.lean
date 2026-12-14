import IPRADerivations.Algebra.DividedPowers.DescendedSepticScalars
import IPRADerivations.Algebra.DividedPowers.MarkedSeptic

/-! # The change of marked point with integral corrections at seven

Use h = −(3+w)/2 in the new chart and H = −K in the old chart.
With relative speed r = ηw, the two cleared Gaussian corrections
differ by −7(1+w)/2. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem descended_marked_change (ρ a A K η : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (sq : constantTable c ρ ^ 2 = -7)
    (curve : 2 * constantTable c a ^ 2 = 15 - 3 * constantTable c ρ)
    (old : constantTable c A ^ 2 = 3 * constantTable c K)
    (eta : constantTable c η ^ 4 = -1)
    (align : constantTable c η ^ 2 * constantTable c K = -constantTable c ρ) :
    let W := halfComplement c.q c.F c.R c.S ρ
    let h := coeffMul c.q c.F c.R c.S ρ (septicWeight c.q c.F c.R c.S ρ)
    let H := coeffScale c.q c.F (pred c.q) K
    let t := coeffAdd c.q c.F (coeffUnit c.q c.F c.R c.S) W
    let r := coeffMul c.q c.F c.R c.S η W
    Marked.Change (constantTable c a) (constantTable c A) (constantTable c t) (constantTable c r) ∧
      2 * (constantTable c h - constantTable c r ^ 2 * constantTable c H) =
        -(7 * constantTable c t) := by
  intro W h H t r
  let w := constantTable c W
  obtain ⟨hw,hα,he⟩ := descended_scalar_equations c ρ odd sq
  have speed : constantTable c η ^ 2 * constantTable c K = 2 * w - 1 := align.trans hα.symm
  unfold r t
  rw [constant_table_add,constant_table_one,constant_table_mul]
  refine ⟨Marked.septic_change _ _ _ _ _ hw eta speed (descended_scalar_curve c ρ a odd curve) old,?_⟩
  have corr : -(4 * constantTable c h) = 6 + 2 * w := by
    unfold h
    rw [constant_table_mul,← _root_.mul_assoc]
    exact he
  rw [show constantTable c H = -constantTable c K from of_table_const_neg c K, mul_pow]
  apply table_two_cancel c odd
  change w^2 + 2 = w at hw
  unfold w at speed corr hw
  linear_combination -corr + 4 * constantTable c W ^ 2 * speed + (8 * constantTable c W + 4) * hw

#print axioms descended_marked_change

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
