import IPRADerivations.Algebra.DividedPowers.EulerThetaAddition
import IPRADerivations.Algebra.DividedPowers.TableConstantSub

/-! # The four-speed theta identity on one computed history

All four theta terms use the same coefficient b. The difference
speed is represented by addition of a multiple of q − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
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

theorem curve_theta_addition (a b r s : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let X := sequence readX M H
    let T := sequence readT M H
    let plus := coeffAdd c.q c.F r s
    let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
    let D := jetRescale c.q c.F c.R c.S M
    let j := ofTable (atLength c M)
    let f z := j (D z T)
    f plus * f minus = f r ^ 2 * f s ^ 2 * den (j (D r X)) (j (D s X)) := by
  intro H M X T plus minus
  let Z := jetConst c.q c.F M
  let t z := ofTable c (Z z)
  have short (z : PTm n) : ofTable c (jetConst c.q c.F c.N z) = t z :=
    (of_table_const_long c M z (le_succ_self _)).symm
  exact euler_theta_addition c (Z r) (Z s)
    (thetaPointAt c a b r (t r) (short r))
    (thetaPointAt c a b s (t s) (short s))
    (thetaPointAt c a b plus (t r + t s) ((of_table_const_add c r s).trans
      (congrArg₂ (· + ·) (short r) (short s))))
    (thetaPointAt c a b minus (t r - t s) ((of_table_const_sub c r s).trans
      (congrArg₂ (· - ·) (short r) (short s))))
    (curve_constant_slope c a) (curve_constant_slope c r) (curve_constant_slope c s)

#print axioms curve_theta_addition

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
