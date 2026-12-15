import IPRADerivations.Algebra.FiniteSeries.CoordinateCoefficients
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.DilationDescent
import IPRADerivations.Algebra.FiniteSeries.MapActionSum

/-! # Linearity of polynomial evaluation on packed residue coordinates

The source and target may have different widths. Only the coordinate
laws of the source and the modular scalar laws of the target are used. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthResidueAdd (subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (subst_scalarVector scalar_vector_at)
open TerminalRowMultiplicity (subst_digitRows)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_eval_zero (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffZero q F) ≐ coeffZero q J := by
  refine packed_eval_zero _ _ _ _ _ _ _ hq ?_
  rw [coordinate_zero]
  ipra_enter [hi] using [subst_digitRows]
  exact zero_coordinates_at _ _ _ (packed_zero_coordinates _ _) hi

theorem monic_eval_add (q J r s X F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffAdd q F A B) ≐
      coeffAdd q J (packedEval q J r s X F A) (packedEval q J r s X F B) := by
  refine packed_eval_add _ _ _ _ _ _ _ _ _ hq ?_
  rw [coordinate_add]
  ipra_enter [hi] using [subst_sumVector]
  exact sum_vector_at _ _ _ _ _ hi

theorem monic_eval_scale (q J r s X F a A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffScale q F a A) ≐
      coeffScale q J a (packedEval q J r s X F A) := by
  refine packed_eval_scale _ _ _ _ _ _ _ _ _ hq ?_
  rw [coordinate_scale]
  ipra_enter [hi] using [subst_scalarVector]
  exact scalar_vector_at _ _ _ _ _ hi

theorem monic_eval_scales (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] homNatScale packedEvalBody q F q J (packedEvalData q J r s X F) := by
  unfold homNatScale homScale
  ipra_enter with [hq] using [subst_inst2,subst_packedEvalData,subst_coeffScale]
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  exact (monic_eval_scale _ _ _ _ _ _ _ _ hq).eqTrans
    (scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem monic_eval_additive (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdditive packedEvalBody q F J (packedEvalData q J r s X F) := by
  refine Prf.andI ((monic_eval_at _ _ _ _ _ _ _).eqTrans (monic_eval_zero _ _ _ _ _ _ hq)) ?_
  ipra_enter with [hq] using [subst_homAdd,subst_packedEvalData]
  unfold homAdd
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  exact (monic_eval_add _ _ _ _ _ _ _ _ hq).eqTrans
    (sum_congr _ _ (monic_eval_at _ _ _ _ _ _ _).eqSymm (monic_eval_at _ _ _ _ _ _ _).eqSymm)

#print axioms monic_eval_additive
#print axioms monic_eval_zero
#print axioms monic_eval_add
#print axioms monic_eval_scale
#print axioms monic_eval_scales

end LeanProofs.IPRA.Algebra.FiniteSeries
