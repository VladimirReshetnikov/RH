import IPRADerivations.Algebra.DividedPowers.EulerAddition
import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.CurvePoint
import IPRADerivations.Algebra.DividedPowers.CurveRescale

/-! # Addition of two arbitrary arguments in the computed history

The same recurrence supplies all three points. In particular this
includes doubling, without a separate choice of tangent formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

open Euler

variable [ModularCoefficients] (c : TableContext Γ)

theorem curve_addition (a b r s : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let X := sequence readX M H
    let Y := sequence readY M H
    let D := jetRescale c.q c.F c.R c.S M
    let A := jetConst c.q c.F M a
    let t := coeffAdd c.q c.F r s
    let j := ofTable (atLength c M)
    let x z := j (D z X)
    let y z := j (D z Y)
    den (x r) (x s) ^ 2 * x t = numX (j A) (x r) (y r) (x s) (y s) ∧
    den (x r) (x s) ^ 3 * y t = numY (j A) (x r) (y r) (x s) (y s) := by
  intro H M X Y D A t
  have p := curve_point c a b
  have v := curve_motion c a b
  obtain ⟨hx, hy⟩ := curve_point_initial c a b
  have ix (z : PTm n) := jet_rescale_initial_zero c.q c.F c.R c.S c.N z X hx
  have iy (z : PTm n) := jet_rescale_initial_zero c.q c.F c.R c.S c.N z Y hy
  have sum := motion_rescale c t v
  unfold t at sum
  rw [of_table_congr c (jet_const_add c.q c.F c.N r s), of_table_add] at sum
  exact euler_addition c A (D r X) (D r Y) (D s X) (D s Y) (D t X) (D t Y)
    (ofTable c (jetConst c.q c.F c.N r)) (ofTable c (jetConst c.q c.F c.N s))
    (ix r) (iy r) (ix s) (iy s) (ix t) (iy t) (curve_constant_slope c a)
    (on_curve_rescale c r p) (on_curve_rescale c s p)
    (motion_rescale c r v) (motion_rescale c s v) sum

#print axioms curve_addition

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
