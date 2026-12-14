import Mathlib.Tactic.LinearCombination
import IPRADerivations.Algebra.DividedPowers.OrdinaryEuler

/-! # The second derivative from two cleared integration identities

For a substitution J of velocity B use W B = 1 and χ B = −G.
Here P, X and M are constant and Z is the indeterminate. Keep
both X factors through the two differentiations. No cancellation
or regularity assumption on X, P or M is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

theorem euler_log_first (P X M Z J A W B H : Jet c)
    (hx : eulerD c X = 0) (hm : eulerD c M = 0)
    (speed : X * eulerD c J = P * X * Z * B)
    (inv : W * B = 1) (outer : eulerD c H = A * W * eulerD c J) :
    eulerD c (X^2 * M * H) = P * X^2 * M * Z * A := by
  have h : eulerD c (X^2 * M) = 0 := by
    rw [sq, eulerD_mul, eulerD_mul, hx, hm]
    simp
  rw [eulerD_mul, h, outer]
  calc
    _ = X * M * A * W * (X * eulerD c J) := by ring
    _ = P * X^2 * M * Z * A * (W * B) := by rw [speed]; ring
    _ = _ := by rw [inv]; ring

theorem euler_log_second (P X M Z J A W B H χ G : Jet c)
    (hp : eulerD c P = 0) (hx : eulerD c X = 0) (hm : eulerD c M = 0)
    (hz : eulerD c Z = Z)
    (speed : X * eulerD c J = P * X * Z * B)
    (inv : W * B = 1) (signed : χ * B = -G)
    (outer : eulerD c H = A * W * eulerD c J)
    (inner : M * eulerD c A = P * χ * eulerD c J) :
    let L := X^2 * M * H
    eulerD c (eulerD c L - L) = -(P^3 * X^2 * Z^2 * G) := by
  have h : eulerD c (P * X^2 * M) = 0 := by
    rw [sq, eulerD_mul, eulerD_mul, eulerD_mul, hp, hx, hm]
    simp
  dsimp only
  rw [eulerD_sub, euler_log_first c P X M Z J A W B H hx hm speed inv outer,
    eulerD_mul, eulerD_mul, h, hz]
  calc
    _ = P * X^2 * Z * (M * eulerD c A) := by ring
    _ = P^2 * X * Z * χ * (X * eulerD c J) := by rw [inner]; ring
    _ = P^3 * X^2 * Z^2 * (χ * B) := by rw [speed]; ring
    _ = _ := by rw [signed, mul_neg]

#print axioms euler_log_first
#print axioms euler_log_second

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
