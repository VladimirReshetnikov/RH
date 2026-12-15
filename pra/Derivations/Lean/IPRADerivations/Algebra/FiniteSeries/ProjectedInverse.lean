import IPRADerivations.Algebra.FiniteSeries.DividedParameter
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.HalvingEquation

/-! # Reducing geometric inverses and halves

A geometric inverse acts as the identity on every projected row
if the error maps to zero. The target relation is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra (project_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit scalarVector)
open Coefficients CoordinateCoefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem map_geometric_inverse (f : PTm 2) (q D R S p I r s x N G : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one I)
    (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom f q D R S p I r s x)
    (z : Γ ⊢[PRAAx] inst2 f N x ≐ coeffZero p I)
    (gi : Γ ⊢[PRAAx] coeffAdd q D (coeffUnit q D R S) (coeffMul q D R S N G) ≐ G) :
    Γ ⊢[PRAAx] inst2 f G x ≐ coeffUnit p I r s := by
  have step := (coeff_map_mul _ _ _ _ _ _ _ _ _ _ N G hom).eqTrans
    ((mul_pair_congr _ _ _ _ z (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
  have unit := coeff_unit_one p I r s hp hi hr
  refine (congrInst2 f gi.eqSymm (.eqRefl x)).eqTrans ?_
  refine (coeff_map_add _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine (sum_congr _ _ (hom.andE₂.andE₁.eqTrans unit.eqSymm) step).eqTrans ?_
  exact (add_comm_vec _ _ _ _).eqTrans ((zero_scalar _ _ _ _ (le_trans Common.one_le_two hp)).eqTrans unit)

variable [CoordinateCoefficients]

theorem project_geometric_action [MonicCoefficients] (q D R S p I r s N G A : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] le one I)
    (hr : Γ ⊢[PRAAx] lt r (pw p I))
    (hom : Γ ⊢[PRAAx] coeffHom projectBody q D R S p I r s (pairT p I))
    (z : Γ ⊢[PRAAx] scalarVector p I one N ≐ coeffZero p I)
    (gi : Γ ⊢[PRAAx] coeffAdd q D (coeffUnit q D R S) (coeffMul q D R S N G) ≐ G) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffMul q D R S G A) ≐ scalarVector p I one A := by
  have unit := map_geometric_inverse _ _ _ _ _ _ _ _ _ _ _ _ hp hi hr hom
    ((project_body _ _ _).eqTrans z) gi
  refine (project_body _ _ _).eqSymm.eqTrans ((coeff_map_mul _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_)
  refine (mul_pair_congr _ _ _ _ unit (project_body _ _ _)).eqTrans ?_
  refine (MonicCoefficients.monic_unit_action _ _ _ _ _ hp hi hr).eqTrans ?_
  rw [coordinate_scale]
  exact shrink_scalar _ _ _ _ (le_trans Common.one_le_two hp) (le_refl _)

theorem project_half_scale [ModularCoefficients] (q p D I A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (div : Γ ⊢[PRAAx] dvd p q) (hi : Γ ⊢[PRAAx] le I D)
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (oddq : Γ ⊢[PRAAx] rem q two ≐ one) :
    Γ ⊢[PRAAx] scalarVector p I one (coeffScale q D (halfUnit q) A) ≐
      coeffScale p I (halfUnit p) (scalarVector p I one A) := by
  let H := coeffScale q D (halfUnit q) A
  let Z := scalarVector p I one H
  have eq : Γ ⊢[PRAAx] coeffAdd p I Z Z ≐ scalarVector p I one A := by
    rw [coordinate_add]
    refine (project_sum p q D I H H hp hq div hi).eqSymm.eqTrans ?_
    have dbl := coeff_double_half q D A hq oddq
    dsimp only at dbl
    rw [coordinate_add, coordinate_scale q D one] at dbl
    exact (scalar_coordinate_congr _ _ _ dbl).eqTrans (project_normalized_vector _ _ _ _ _ hp hq div hi)
  have red : Γ ⊢[PRAAx] coeffScale p I one Z ≐ Z := by
    rw [coordinate_scale]
    exact shrink_scalar _ _ _ _ hp (le_refl _)
  exact red.eqSymm.eqTrans ((coeff_half_double p I Z hp odd).eqSymm.eqTrans
    (scalar_right_congr _ _ _ eq))

#print axioms map_geometric_inverse
#print axioms project_geometric_action
#print axioms project_half_scale

end LeanProofs.IPRA.Algebra.FiniteSeries
