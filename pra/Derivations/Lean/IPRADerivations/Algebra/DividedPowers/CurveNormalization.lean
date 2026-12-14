import IPRADerivations.Algebra.DividedPowers.CurveEquations
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # Natural scaling by one fixes the computed Y derivatives

The constant series in the Y equation has normalized rows. Every
other summand is already a scalar multiple. This gives normalization
at every index without any normalization assumption on a or b. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normal_scale (q F k X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F k X) ≐ coeffScale q F k X := by
  ipra_rw [scale_mul _ _ _ _ _ hq,one_mul] using [subst_coeffScale]

private theorem normal_unit_row (q F R S i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let c := inst2 constantBody i (constantData q F (coeffUnit q F R S))
    Γ ⊢[PRAAx] coeffScale q F one c ≐ c := by
  dsimp only
  ipra_cases (zero_or_succ i) as [z,k] with [hq,hF,hR]
  · ipra_rw [z,constant_zero] using [subst_coeffScale,subst_inst2]
    exact coeff_unit_one _ _ _ _ hq hF hR
  · ipra_rw [k,constant_succ] using [subst_coeffScale,subst_inst2]
    exact scalar_zero_vec _ _ _

theorem curve_y_normal {q F R S a b N H i : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (eqs : Γ ⊢[PRAAx] curveEquations q F R S a b N H) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] coeffScale q F one (inst2 readY i H) ≐ inst2 readY i H := by
  ipra_cases (zero_or_succ i) as [z,k] with [hq,hF,hR,eqs,hi]
  · ipra_rw [z,readY_row eqs.andE₁] using [subst_coeffScale,subst_inst2]
    exact scalar_zero_vec _ _ _
  · have pos := le_trans Common.one_le_two hq
    have row := readY_row (curve_equations_at eqs (le_congr k (.eqRefl _) hi))
    ipra_rw [k,row] using [subst_coeffScale,subst_inst2]
    refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ ?_ (normal_scale _ _ _ _ pos))
    exact (scalar_sum_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _
      (normal_unit_row _ _ _ _ _ hq hF hR) (normal_scale _ _ _ _ pos))

#print axioms curve_y_normal

end LeanProofs.IPRA.Algebra.DividedPowers
