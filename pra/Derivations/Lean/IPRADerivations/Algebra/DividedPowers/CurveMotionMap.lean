import IPRADerivations.Algebra.DividedPowers.EulerTableStep

/-! # Transport of the cubic and the two velocity equations

A ring homomorphism on the quotient suffices for the cubic.
For the velocity equations the images of the slopes are needed
as well. The speed can be any element of the source ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] {m : ℕ} {Δ : List (Fm PTm m)}
  {c : TableContext Γ} {b : TableContext Δ} (f : Carrier c →+* Carrier b)
  (σ : PTm n → PTm m) (values : ∀ X, f (ofTable c X) = ofTable b (σ X))
  (slopes : ∀ X, f (slope c X) = slope b (σ X))

include values in
theorem on_curve_map {a x y : PTm n} (p : onCurve c a x y) :
    onCurve b (σ a) (σ x) (σ y) := by
  unfold onCurve at p ⊢
  simpa only [map_add, map_mul, map_pow, values] using congrArg f p

include values slopes in
theorem motion_map {a x y : PTm n} {r : Carrier c} (v : motion c a x y r) :
    motion b (σ a) (σ x) (σ y) (f r) := by
  constructor
  · simpa only [map_mul, map_add, map_ofNat, values, slopes] using congrArg f v.1
  · simpa only [map_mul, map_add, map_ofNat, map_sub, map_pow, map_one, values, slopes] using congrArg f v.2

include slopes in
theorem zero_slope_map {a : PTm n} (ha : slope c a = 0) : slope b (σ a) = 0 :=
  (slopes a).symm.trans ((congrArg f ha).trans (map_zero f))

#print axioms on_curve_map
#print axioms motion_map
#print axioms zero_slope_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
