import IPRADerivations.Algebra.FiniteSeries.OrbitProjection
import IPRADerivations.Algebra.FiniteSeries.CoordinateNormalization

/-! # Compute the filtered coordinate from the action of a generator

The polynomial implementing Y(Z z) need not be normalized. The
tangent of the selected part and divisibility of Y suffice. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def orbitCoordinate (q F R S d Z g m r : PTm n) :=
  let V := coeffPower q F R S Z (monus m one)
  coordinateError q F (succ d) (orbitProjection q F R S d V g m r)
omit [Coefficients] in
ipra_subst orbitCoordinate [subst_coordinateError,subst_orbitProjection,subst_coeffPower]

variable [ModularCoefficients]

theorem orbit_coordinate (q F R S p d Z Y g m r : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m)
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (r*m) q ≐ one)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScale q F p (coeffUnit q F R S))
    (div : Γ ⊢[PRAAx] jetDivisible q F p (succ d) Y)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (act : Γ ⊢[PRAAx] jetRescale q F R S (succ d) Z Y ≐ evalJet q F R S d (succ d) Y g) :
    let E := orbitCoordinate q F R S d Z g m r
    Γ ⊢[PRAAx] jetVanish q F (succ d) E two ⋏
      congruencePart q F (succ d) m one Y ≐ evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E) := by
  let V := coeffPower q F R S Z (monus m one)
  have pair : Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S Z one) V ≐ coeffUnit q F R S := by
    refine (coeff_power_add _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
    exact (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le hm).eqSymm).eqTrans hz.andE₁
  have proj := orbit_projection q F R S d Z V Y g m one r hq hF hR hd hm hz pair inv low fixed act
  refine .andI (coordinate_error_order _ _ _ _) ?_
  exact coordinate_normalization _ _ _ _ _ _ _ _ _ hq hF hR hd low tan
    (congruence_part_vanish _ _ _ _ _ _ _ low)
    (congruence_part_tangent _ _ _ _ _ (Common.succ_le_succ hd)) div proj

#print axioms orbit_coordinate

end LeanProofs.IPRA.Algebra.FiniteSeries
