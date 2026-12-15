import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.SingleSlot
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers

/-! # Evaluate a packed basis vector in any modular coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem packed_eval_basis (q J r s X F A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hi : Γ ⊢[PRAAx] lt i F)
    (basis : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift F) ⟶
      entry (Syn.shift A) (var 0) ≐ eqb (var 0) (Syn.shift i))) :
    Γ ⊢[PRAAx] packedEval q J r s X F A ≐ coeffPower q J r s X i := by
  have pos := le_trans Common.one_le_two hq
  refine (fold_single_slot packedEvalTerm _ _ _ _ _ pos hi ?_).eqTrans ?_
  · ipra_enter [hj,ne] with [pos] using [subst_crossData]
    have z := (basis.allOpen.wk2.impE hj).eqTrans (eqb_of_ne (.impI (ne.wk.impE (.eqSymm .hyp0))))
    refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (ModularCoefficients.coeff_scale_dvd _ _ _ _ pos ?_)
    exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)
  · have hit : Γ ⊢[PRAAx] entry A i ≐ eqb i i := by
      ipra_elim basis at i with [hi] using [subst_entry,eqb]
    refine (sum_congr _ _ (.eqRefl _) (monic_eval_term _ _ _ _ _ _ _)).eqTrans ?_
    refine (zero_scalar _ _ _ _ pos).eqTrans ?_
    ipra_rw [hit.eqTrans (eqb_of_eq (.eqRefl _))] using [subst_coeffScale]
    exact one_fixes_power q J r s X i hq hJ hr

#print axioms packed_eval_basis

end LeanProofs.IPRA.Algebra.FiniteSeries
