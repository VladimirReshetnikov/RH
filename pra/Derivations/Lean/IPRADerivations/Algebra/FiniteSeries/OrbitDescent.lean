import IPRADerivations.Algebra.FiniteSeries.LinearEvaluation
import IPRADerivations.Algebra.FiniteSeries.CongruenceMap
import IPRADerivations.Algebra.FiniteSeries.OrbitCoordinate

/-! # Select degrees using a root in an extension algebra

Average upstairs and project the resulting polynomial. All
normalization, including replacement of the linear term, happens
in the original algebra. The projection needs to be linear only
over the base algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def descendedOrbit (j : PTm 2) (q F J r s y d Z g m b : PTm n) :=
  let V := coeffPower q J r s Z (monus m one)
  let C := orbitProjection q J r s d V g m b
  coordinateError q F (succ d) (jetMap j (succ d) y C)
omit [Coefficients] in
ipra_subst descendedOrbit [subst_coordinateError,subst_jetMap,subst_orbitProjection,subst_coeffPower]

variable [ModularCoefficients]

theorem orbit_descent (f j : PTm 2) (q F R S J r s x y p d Z Y g m b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hom : Γ ⊢[PRAAx] coeffHom f q F R S q J r s x)
    (ret : Γ ⊢[PRAAx] coeffRetraction f j q F x y)
    (lin : Γ ⊢[PRAAx] coeffLinear f j q F R S J r s x y)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le one m)
    (hz : Γ ⊢[PRAAx] separatedPowers q J r s Z m)
    (inv : Γ ⊢[PRAAx] rem (b*m) q ≐ one)
    (low : Γ ⊢[PRAAx] jetVanish q F (succ d) Y one)
    (tan : Γ ⊢[PRAAx] entry Y one ≐ coeffScale q F p (coeffUnit q F R S))
    (div : Γ ⊢[PRAAx] jetDivisible q F p (succ d) Y)
    (fixed : Γ ⊢[PRAAx] jetAct q F R S (succ d) (coeffUnit q F R S) Y ≐ Y)
    (act : let A := jetMap f (succ d) x Y
      Γ ⊢[PRAAx] jetRescale q J r s (succ d) Z A ≐ evalJet q J r s d (succ d) A g) :
    let E := descendedOrbit j q F J r s y d Z g m b
    Γ ⊢[PRAAx] jetVanish q F (succ d) E two ⋏
      congruencePart q F (succ d) m one Y ≐ evalJet q F R S d (succ d) Y (coordinateGenerator q F R S d E) := by
  let V := coeffPower q J r s Z (monus m one)
  have pair : Γ ⊢[PRAAx] coeffMul q J r s (coeffPower q J r s Z one) V ≐ coeffUnit q J r s := by
    refine (coeff_power_add _ _ _ _ _ _ _ hq hJ hr).eqSymm.eqTrans ?_
    exact (coeff_power_congr _ _ _ _ (.eqRefl _) (eq_add_of_le hm).eqSymm).eqTrans hz.andE₁
  have start := jet_map_vanish f _ _ _ _ _ _ _ _ _ _ _ _ hom low
  have ext := jet_map_action_fixed f _ _ _ _ _ _ _ _ _ _ _ hom fixed
  have up := orbit_projection q J r s d Z V (jetMap f (succ d) x Y) g m one b hq hJ hr hd hm hz pair
    inv start ext act
  have map := (jet_map_congruence_part f _ _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans up
  have fix := congruence_part_action_fixed _ _ _ _ _ m one _ _ fixed
  have pos := le_trans Common.one_le_two hq
  have norm := (jet_scale_congr _ _ _ (.eqRefl one) fix.eqSymm).eqTrans
    ((scale_one_action _ _ _ _ _ _ _ pos).eqTrans fix)
  have eq := descend_evaluation f j _ _ _ _ _ _ _ _ _ _ _ _ _ _ hom ret lin norm map
  refine .andI (coordinate_error_order _ _ _ _) ?_
  exact coordinate_normalization _ _ _ _ _ _ _ _ _ hq hF hR hd low tan
    (congruence_part_vanish _ _ _ _ _ _ _ low)
    (congruence_part_tangent _ _ _ _ _ (Common.succ_le_succ hd)) div eq

#print axioms orbit_descent

end LeanProofs.IPRA.Algebra.FiniteSeries
