import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.MonicUnitAction
import IPRADerivations.Algebra.FiniteSeries.CoordinateEvaluation

/-! # Reducing an action identity to the monic basis

A fixed multiplier B acts after evaluation by Z as soon as this is true
on each of the F basis vectors. A scalar multiple of such a vector
contributes the same scalar multiple of the corresponding power of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.FiniteAlgebra (basisSumBody)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}


theorem monic_eval_action (q F R S J r s X B Z A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le one J)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      packedEval (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift X) (Syn.shift F)
        (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
          (Syn.shift B) (basis (Syn.shift q) (Syn.shift F) (var 0))) ≐
      coeffMul (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift Z)
        (coeffPower (Syn.shift q) (Syn.shift J) (Syn.shift r) (Syn.shift s) (Syn.shift X) (var 0)))) :
    Γ ⊢[PRAAx] packedEval q J r s X F (coeffMul q F R S B A) ≐
      coeffMul q J r s Z (packedEval q J r s X F A) := by
  have pos := le_trans Common.one_le_two hq
  have split := (mul_pair_congr q F R S (.eqRefl B) (coordinate_basis_sum q F A hq)).eqTrans
    ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (one_product _ _ _ _ _ _ pos))
  refine (monic_eval_congr _ _ _ _ _ _ split.eqSymm).eqTrans ((monic_eval_at _ _ _ _ _ _ _).eqSymm.eqTrans ?_)
  refine map_action_sum packedEvalBody basisSumBody packedEvalTerm _ _ _ _ _ _ _ _ _ _ _ _ _ pos
    (monic_eval_additive _ _ _ _ _ _ pos) ?_
  ipra_enter [hi] with [pos,hF,hJ] using [subst_packedEvalData,subst_crossData]
  refine (monic_eval_at _ _ _ _ _ _ _).eqTrans ?_
  refine (monic_eval_congr _ _ _ _ _ _ ((mul_pair_congr _ _ _ _ (.eqRefl _) (coordinate_basis_at _ _ _ _)).eqTrans
    (coeff_scalar_right _ _ _ _ _ _ _ pos hF))).eqTrans ?_
  refine (monic_eval_scale _ _ _ _ _ _ _ _ pos).eqTrans ?_
  refine (scalar_right_congr _ _ _ (rows.allOpen.wk.impE hi)).eqTrans ?_
  exact (coeff_scalar_right _ _ _ _ _ _ _ pos hJ).eqSymm.eqTrans
    (mul_pair_congr _ _ _ _ (.eqRefl _) (monic_eval_term _ _ _ _ _ _ _).eqSymm)

#print axioms monic_eval_action

end LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients
