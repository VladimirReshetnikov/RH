import IPRADerivations.Algebra.DividedPowers.RationalMapMotion
import IPRADerivations.Algebra.DividedPowers.CurveMotion
import IPRADerivations.Algebra.DividedPowers.CurvePoint
import IPRADerivations.Algebra.DividedPowers.CurveRescale

/-! # Realize a rational map on the computed curve

All tests refer to the source history. Rescaling this same history
by z supplies a second solution of the differential system. -/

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

variable [ModularCoefficients] (c : TableContext Γ)

def curveMapIdentities (a b z A B C : PTm n) : Prop :=
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let M := succ c.N
  mapIdentities c (jetConst c.q c.F M a) (sequence readX M H) (sequence readY M H)
    A B C (ofTable c (jetConst c.q c.F c.N z))

theorem curve_rational_map (a b z A B C : PTm n)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero c.q c.F)
    (hB : Γ ⊢[PRAAx] entry B zero ≐ coeffUnit c.q c.F c.R c.S)
    (ids : curveMapIdentities c a b z A B C) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let M := succ c.N
    let X := sequence readX M H
    let Y := sequence readY M H
    let D := jetRescale c.q c.F c.R c.S M z
    let v := velocity c.q c.F c.R c.S M (jetConst c.q c.F M a)
    let t := ofTable (atLength c M)
    t B * t (D X) = t A ∧ t B ^ 2 * t (v (D X) (D Y)) = t C * t (v X Y) := by
  intro H M X Y D
  have h := curve_motion c a b
  obtain ⟨hx, hy⟩ := curve_point_initial c a b
  exact rational_map_motion c _ X Y (D X) (D Y) A B C _ hx hy
    (jet_rescale_initial_zero c.q c.F c.R c.S c.N z X hx)
    (jet_rescale_initial_zero c.q c.F c.R c.S c.N z Y hy)
    hA hB (curve_constant_slope c a) h (motion_rescale c z h) ids

#print axioms curve_rational_map

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
