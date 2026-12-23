import IPRADerivations.Algebra.FiniteSeries.PackedScalarPower
import IPRADerivations.Algebra.FiniteSeries.HenselRootsAndUnits

/-! # Transporting a scalar power sum

A coefficient map sends the point of evaluation to its image. The natural
coefficients are given by the same program in both algebras. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence)

variable [Coefficients] [ModularCoefficients] [UnitalCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {φ : PTm 2}
  {q F R S q' F' R' S' x : PTm n}

theorem coeff_map_scalar_power_sum (r : PTm 2) (W m y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hq' : Γ ⊢[PRAAx] le two q') (hF' : Γ ⊢[PRAAx] le one F') (hR' : Γ ⊢[PRAAx] lt R' (pw q' F'))
    (hom : Γ ⊢[PRAAx] coeffHom φ q F R S q' F' R' S' x) :
    Γ ⊢[PRAAx] inst2 φ (scalarPowerSum r q F R S W m y) x ≐
      scalarPowerSum r q' F' R' S' (inst2 φ W x) m y := by
  refine (congrInst2 φ (scalar_power_sum_eq_packed_eval r q F R S W m y) (.eqRefl x)).eqTrans ?_
  exact (coeff_map_packedEval φ q F R S q' F' R' S' x W m (sequence r m y)
    hq hF hR hq' hF' hR' hom).eqTrans
      (scalar_power_sum_eq_packed_eval r q' F' R' S' (inst2 φ W x) m y).eqSymm

#print axioms coeff_map_scalar_power_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
