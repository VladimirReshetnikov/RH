import IPRADerivations.Algebra.DividedPowers.ThetaPoint
import IPRADerivations.Algebra.DividedPowers.ThetaSpeedSum
import IPRADerivations.Algebra.DividedPowers.ThetaPairProducts
import IPRADerivations.Algebra.DividedPowers.EulerDifference
import IPRADerivations.Algebra.DividedPowers.EulerThetaDenominator

/-! # The theta addition law from the first-order system

The table Q is the difference between the negative logarithmic
derivatives of L and F. Prove DQ + D′ = 0 using the Euler formulas
at both signs. Then L and FD have equal constant and satisfy the
same first-order equation. All four tables may have arbitrary
length, even over coefficient rings with zero divisors. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem euler_theta_addition {a b : PTm n} (R S : PTm n)
    (p : ThetaPoint c a b (ofTable c R)) (q : ThetaPoint c a b (ofTable c S))
    (plus : ThetaPoint c a b (ofTable c R + ofTable c S))
    (minus : ThetaPoint c a b (ofTable c R - ofTable c S))
    (ha : slope c a = 0) (hr : slope c R = 0) (hs : slope c S = 0) :
    let j := ofTable (atLength c (succ c.N))
    j plus.f * j minus.f = j p.f ^ 2 * j q.f ^ 2 * den (j p.x) (j q.x) := by
  let t := ofTable c
  let r := t R
  let s := t S
  let D := thetaDen c p.x q.x
  let dD := thetaDenVelocity c a p.x p.y q.x q.y R S
  let Q := thetaSpeedSum c R S p.v q.v plus.v minus.v
  let g := -(2 * r * t p.v + 2 * s * t q.v)
  have h₁ := (euler_addition c a _ _ _ _ _ _ r s p.ix p.iy q.ix q.iy plus.ix plus.iy
    ha p.point q.point p.move q.move plus.move).1
  have h₂ := euler_difference_x c a _ _ _ _ _ _ r s p.ix p.iy q.ix q.iy minus.ix minus.iy
    ha p.point q.point p.move q.move minus.move
  let ρ := restrict (atLength c (succ c.N)) c.N (le_succ_self _)
  have hPlus := congrArg ρ h₁
  have hMinus := congrArg ρ h₂
  simp only [den, numX, map_mul, map_add, map_sub, map_pow, map_one, map_neg, map_ofNat] at hPlus hMinus
  have log : t D * slope c dD - t dD ^ 2 = -t D ^ 2 * slope c Q := by
    unfold t D dD Q
    rw [of_table_theta_den, slope_theta_den_velocity c _ _ _ _ _ _ _ ha hr hs p.move q.move,
      of_table_theta_den_velocity, theta_speed_slope c hr hs p.theta q.theta plus.theta minus.theta]
    exact theta_denominator (t a) (t b) (t p.x) (t p.y) (t q.x) (t q.y) r s
      (t plus.x) (t minus.x) p.point q.point hPlus hMinus
  obtain ⟨hL,hF,sL,sF,jL,jF⟩ := theta_pair_products c p.theta q.theta plus.theta minus.theta
    p.init q.init plus.init minus.init
  have h := table_log_derivative c D dD Q (thetaPairL c plus.f minus.f) (thetaPairF c p.f q.f)
    g (slope c Q) (slope c dD) (theta_den_initial c _ _ q.ix)
    (theta_den_velocity_initial c _ _ _ _ _ _ _ p.ix q.ix)
    (theta_speed_initial c R S _ _ _ _ p.iv q.iv plus.iv minus.iv) hL hF
    (slope_theta_den c _ _ _ _ _ _ _ p.move q.move) rfl rfl log
    (by rw [theta_speed_value]
        exact sL) sF
  dsimp only [D] at h
  rw [jL, jF, of_table_theta_den_full] at h
  exact h

#print axioms euler_theta_addition

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
