import IPRADerivations.Algebra.DividedPowers.ThetaSecondOrder
import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.CurveThetaMotion
import IPRADerivations.Algebra.DividedPowers.CurvePoint
import IPRADerivations.Algebra.DividedPowers.RationalVelocity
import IPRADerivations.Algebra.DividedPowers.TableCoefficient

/-! # The translated curve determines theta through a² and b -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem curve_second_order (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let x := sequence readX M H
    let y := sequence readY M H
    let A := jetConst c.q c.F M a
    let u := velocity c.q c.F c.R c.S M A x y
    SecondOrderTheta c (constantTable c a ^ 2) (constantTable c b)
      x u (sequence readV M H) (sequence readT M H) := by
  intro H M x y A u
  obtain ⟨ix,iy⟩ := curve_point_initial c a b
  obtain ⟨iv,it⟩ := curve_theta_initial c a b
  have mot := curve_motion c a b
  have th := curve_theta_motion c a b
  have len := le_succ_self (Γ := Γ) c.N
  refine ⟨ix,velocity_initial _ _ _ _ _ _ _ _ (Common.one_le_succ _) ix iy,iv,it,?_,?_,?_,?_⟩
  · exact (slope_x_velocity c M A x y 1 len mot).trans (_root_.one_mul _)
  · have e := slope_velocity c M A x y 1 (le_refl _) (curve_constant_slope c a) mot
    unfold A at e
    rw [_root_.one_mul,of_table_const_long c M a len] at e
    exact e
  · have e := th.1
    rw [_root_.one_mul,of_table_const_long c _ b len] at e
    exact e
  · simpa only [_root_.one_mul] using th.2

theorem curve_theta_of_second_order (a b : PTm n) {x u v t : PTm n}
    (s : SecondOrderTheta c (constantTable c a ^ 2) (constantTable c b) x u v t) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let j := ofTable (atLength c (succ c.N))
    j (sequence readT (succ c.N) H) = j t :=
  (second_order_theta_unique c (curve_second_order c a b) s).2.2.2

theorem curve_theta_of_square (a A b : PTm n)
    (e : constantTable c a ^ 2 = constantTable c A ^ 2) :
    let theta := fun z => sequence readT (succ c.N) (curveHistory c.q c.F c.R c.S z b c.N)
    let j := ofTable (atLength c (succ c.N))
    j (theta a) = j (theta A) := by
  have s := curve_second_order c A b
  dsimp only at s
  rw [← e] at s
  exact curve_theta_of_second_order c a b s

#print axioms curve_second_order
#print axioms curve_theta_of_second_order
#print axioms curve_theta_of_square

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
