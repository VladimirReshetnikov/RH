import IPRADerivations.Algebra.FiniteSeries.CoefficientChain
import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation

/-! # Coefficient programs with normalized output

Normalization passes from the last step to the composite. Polynomial
evaluation normalizes even when given arbitrary coordinate codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def reducedOutput (f : PTm 2) (p I x : PTm n) :=
  Fm.all (coeffScale (Syn.shift p) (Syn.shift I) one (inst2 f (var 0) (Syn.shift x)) ≐
    inst2 f (var 0) (Syn.shift x))
omit [Coefficients] in
ipra_subst reducedOutput [subst_inst2,subst_coeffScale,Syn.subst_shift,Syn.shift_subst]

theorem reduced_output_at (f : PTm 2) (p I x A : PTm n)
    (h : Γ ⊢[PRAAx] reducedOutput f p I x) :
    Γ ⊢[PRAAx] coeffScale p I one (inst2 f A x) ≐ inst2 f A x := by
  ipra_elim h at A using [reducedOutput,subst_inst2,subst_coeffScale]

theorem monic_eval_output (q J r s X F : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] reducedOutput packedEvalBody q J (packedEvalData q J r s X F) := by
  unfold reducedOutput
  ipra_enter with [hq] using [subst_coeffScale,subst_inst2,subst_packedEvalData]
  exact (scalar_right_congr _ _ _ (monic_eval_at _ _ _ _ _ _ _)).eqTrans
    ((monic_eval_reduced _ _ _ _ _ _ _ hq).eqTrans (monic_eval_at _ _ _ _ _ _ _).eqSymm)

theorem reduced_chain (f g : PTm 2) (q F x y : PTm n)
    (red : Γ ⊢[PRAAx] reducedOutput g q F y) :
    Γ ⊢[PRAAx] reducedOutput (coeffChain f g) q F (pairT x y) := by
  unfold reducedOutput
  ipra_enter with [red] using [subst_coeffScale,subst_inst2,subst_reducedOutput]
  exact (scalar_right_congr _ _ _ (coeff_chain_at _ _ _ _ _)).eqTrans
    ((reduced_output_at _ _ _ _ _ red).eqTrans (coeff_chain_at _ _ _ _ _).eqSymm)

#print axioms reduced_output_at
#print axioms monic_eval_output
#print axioms reduced_chain

end LeanProofs.IPRA.Algebra.FiniteSeries
