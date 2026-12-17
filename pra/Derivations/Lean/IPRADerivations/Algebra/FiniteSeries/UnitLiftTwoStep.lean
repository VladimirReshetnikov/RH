import IPRADerivations.Algebra.FiniteSeries.UnitLift
import IPRADerivations.Algebra.FiniteSeries.SumCancellation

/-! # Inverting a unit modulo an ideal with two generators

`unit_lift_two_step`: in a monic packet with `q ∣ p^k`, suppose

  `c·w + m + p·H = 1`   and   `m^D = p·Z`.

Then `c` is a unit. With `G = 1 + m + ⋯ + m^(D−1)` one has
`c·(w·G) = 1 − p·h₂`, `h₂ = H·G + Z`, and the geometric sum in `p·h₂`
finishes. No binomial expansion is used: the defect `m + p·H` is removed in
two steps, first `m` up to a multiple of `p`, then the multiple of `p`.

This is the situation of an element that is a unit modulo `(m, p)` when `m` is
nilpotent modulo `p`: for the tower packet, `m` is a multiple of the parameter
`X` and `X^D = pU₀`. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open MonicCoefficients (monic_unit_action)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)}

/-- A unit modulo `(m, p)`, with `m^D ∈ (p)` and `q ∣ p^k`, is a unit. -/
theorem unit_lift_two_step (q F R S c w m H p Z D k : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hpk : Γ ⊢[PRAAx] dvd q (pw p k))
    (e1 : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F m (coeffScale q F p H)) (coeffMul q F R S c w) ≐
      coeffUnit q F R S)
    (pm : Γ ⊢[PRAAx] coeffPower q F R S m D ≐ coeffScale q F p Z) :
    let G := geometric q F R S m D
    let h₂ := coeffAdd q F (coeffMul q F R S H G) Z
    Γ ⊢[PRAAx] coeffMul q F R S c
      (coeffMul q F R S (coeffMul q F R S w G) (geometric q F R S (coeffScale q F p h₂) k)) ≐
        coeffUnit q F R S := by
  intro G h₂
  have pos := le_trans Common.one_le_two hq
  let cw := coeffMul q F R S c w
  let pH := coeffScale q F p H
  let mG := coeffMul q F R S m G
  let pHG := coeffMul q F R S pH G
  let cwG := coeffMul q F R S cw G
  let mD := coeffPower q F R S m D
  -- multiply the hypothesis by `G`
  have E3 : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F mG pHG) cwG ≐ coeffScale q F one G :=
    ((add_mul_vec q F R S (coeffAdd q F m pH) cw G pos).eqTrans
      (sum_congr q F (add_mul_vec q F R S m pH G pos) (.eqRefl cwG))).eqSymm.eqTrans
      ((mul_pair_congr q F R S e1 (.eqRefl G)).eqTrans (monic_unit_action q F R S G hq hF hR))
  -- add `m^D` and use the partial geometric sum
  have L : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F (coeffAdd q F mG pHG) cwG) mD ≐
      coeffAdd q F mG (coeffUnit q F R S) :=
    (sum_congr q F E3 (.eqRefl mD)).eqTrans
      ((coeff_add_one_scaled q F G mD pos).eqTrans
        ((geometric_partial q F R S m D pos hF).eqTrans (add_comm_vec q F _ mG)))
  have assoc : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F (coeffAdd q F mG pHG) cwG) mD ≐
      coeffAdd q F mG (coeffAdd q F pHG (coeffAdd q F cwG mD)) :=
    (add_assoc_vec q F (coeffAdd q F mG pHG) cwG mD pos).eqTrans
      (add_assoc_vec q F mG pHG (coeffAdd q F cwG mD) pos)
  have Q : Γ ⊢[PRAAx] coeffAdd q F pHG (coeffAdd q F cwG mD) ≐ coeffUnit q F R S :=
    coeff_add_cancel_left q F _ _ mG pos (coeff_add_reduced_any q F _ _ pos)
      (unit_reduced q F R S hq hF hR) (assoc.eqSymm.eqTrans L)
  -- collect the multiple of `p`
  have T : Γ ⊢[PRAAx] coeffAdd q F cwG (coeffAdd q F pHG mD) ≐ coeffUnit q F R S :=
    ((add_assoc_vec q F cwG pHG mD pos).eqSymm.eqTrans
      ((sum_congr q F (add_comm_vec q F cwG pHG) (.eqRefl mD)).eqTrans
        (add_assoc_vec q F pHG cwG mD pos))).eqTrans Q
  have part : Γ ⊢[PRAAx] coeffAdd q F pHG mD ≐ coeffScale q F p h₂ :=
    (sum_congr q F (coeff_scalar_left q F R S p H G pos) pm).eqTrans
      (scalar_sum_vec q F p (coeffMul q F R S H G) Z pos).eqSymm
  have T' : Γ ⊢[PRAAx] coeffAdd q F cwG (coeffScale q F p h₂) ≐ coeffUnit q F R S :=
    (sum_congr q F (.eqRefl cwG) part.eqSymm).eqTrans T
  have defect : Γ ⊢[PRAAx] coeffMul q F R S c (coeffMul q F R S w G) ≐
      coeffAdd q F (coeffUnit q F R S) (coeffScale q F (pred q) (coeffScale q F p h₂)) :=
    (coeff_mul_assoc q F R S c w G hq hF hR).eqSymm.eqTrans
      (coeff_sub_of_add q F cwG (coeffScale q F p h₂) (coeffUnit q F R S) pos
        (one_product q F R S cw G pos) (coeff_scale_one_scale q F p h₂ pos) T')
  exact unit_lift_scaled q F R S c (coeffMul q F R S w G) p h₂ k hq hF hR hpk defect

#print axioms unit_lift_two_step

end LeanProofs.IPRA.Algebra.FiniteSeries
