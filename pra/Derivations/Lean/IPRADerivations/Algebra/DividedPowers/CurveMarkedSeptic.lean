import IPRADerivations.Algebra.DividedPowers.CurveMarkedTheta
import IPRADerivations.Algebra.DividedPowers.MarkedSeptic
import IPRADerivations.Algebra.DividedPowers.TableDerivativeFactor

/-! # The two degree-seven theta series at common speed seven

Write w = λ and α = 2w − 1. Before the Gaussian correction both
curves use zero shift. The old argument is 7ηλ z and the new
argument is 7z. The square of the multiplier is 1 + (1+λ)x.
All the correction coefficients are evaluated without dividing by 7. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem curve_marked_septic (a A W η : PTm n) (k : Carrier c)
    (hw : constantTable c W^2 + 2 = constantTable c W)
    (hη : constantTable c η^4 = -1) (hα : constantTable c η^2 * k = 2 * constantTable c W - 1)
    (ha : constantTable c a^2 = 6 + 3 * constantTable c W) (hA : constantTable c A^2 = 3*k) :
    let M := succ c.N
    let j := ofTable (atLength c M)
    let add := coeffAdd c.q c.F
    let mul := coeffMul c.q c.F c.R c.S
    let scale := coeffScale c.q c.F
    let unit := coeffUnit c.q c.F c.R c.S
    let zero := coeffZero c.q c.F
    let m := scale (num 7) unit
    let z := mul m (mul η W)
    let α := add (scale two W) (scale (pred c.q) unit)
    let e := scale (num 7) (add (scale (num 3) unit) W)
    let E := scale (num 14) (mul α (mul W W))
    let H := curveHistory c.q c.F c.R c.S a zero c.N
    let J := curveHistory c.q c.F c.R c.S A zero c.N
    let D i q := j (jetRescale c.q c.F c.R c.S M i q)
    let G i := j (gaussian c.q c.F c.R c.S M i)
    (D z (sequence readT M J) * G E)^2 =
      (D m (sequence readT M H) * G e)^2 *
        (1 + (1 + constantTable (atLength c M) W) * D m (sequence readX M H)) := by
  intro M j add mul scale unit nil m z α e E H J D G
  let t := add unit W
  let r := mul η W
  have change : Marked.Change (constantTable c a) (constantTable c A)
      (constantTable c t) (constantTable c r) := by
    unfold t add unit r mul
    rw [constant_table_add, constant_table_one, constant_table_mul]
    exact Marked.septic_change _ _ _ _ k hw hη hα ha hA
  have balance : constantTable c m^2 * (constantTable c nil - constantTable c r^2 * constantTable c nil) +
      constantTable c e - constantTable c E = constantTable c m^2 * constantTable c t := by
    have speed : constantTable c m = 7 := by
      change tableScalar c (num 7) = 7
      simpa using table_scalar_num c 7
    have three : constantTable c (scale (num 3) unit) = 3 := by
      change tableScalar c (num 3) = 3
      simpa using table_scalar_num c 3
    have old : constantTable c α = 2 * constantTable c W - 1 := by
      refine (of_table_const_sub c (scale two W) unit).trans ?_
      exact congrArg₂ (· - ·) (constant_table_two c W) (constant_table_one c)
    unfold e E t nil
    change constantTable c m ^ 2 * _ + constantTable c (coeffScale c.q c.F (num 7) _) -
      constantTable c (coeffScale c.q c.F (num 14) _) = _
    rw [speed,constant_table_zero,constant_table_scale,constant_table_scale,
      constant_table_add c _ W, three, constant_table_mul c α _, old, constant_table_mul c W W,
      constant_table_add c unit W, constant_table_one, table_scalar_num, table_scalar_num]
    simpa [sq,_root_.mul_assoc] using Marked.septic_balance (constantTable c W) hw
  have eq := curve_marked_theta c a nil A nil t r m e E change balance
  dsimp only at eq
  rw [constant_table_add (atLength c M) unit W,constant_table_one] at eq
  exact eq

#print axioms curve_marked_septic

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
