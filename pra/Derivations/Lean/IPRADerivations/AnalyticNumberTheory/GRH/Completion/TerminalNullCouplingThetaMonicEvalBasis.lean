import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicEval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.FiniteSeries.SingleSlot

/-! # Images of the monic power basis under evaluation -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthMonicUnitReading (power_digit)
open HeckeColengthSelectedDeterminant (residue_word_vector_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monic_eval_basis (q J r s X F i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] monicEval q J r s X F (MonicBasis.basis q F i) ≐ monicPower q J r s X i := by
  have pos := le_trans Common.one_le_two hq
  refine (fold_single_slot monicEvalTerm _ _ _ _ _ pos hi ?_).eqTrans ?_
  · ipra_enter [hj,ne] with [hq,pos] using [subst_crossData,MonicBasis.subst_basis]
    ipra_scope j sh Δ shifting [q,F,i]
    have z := (residue_word_vector_at q' F' (pw q' i') j hj).eqTrans
      ((power_digit q' i' j hq).eqTrans (eqb_of_ne (.impI (ne.wk.impE (.eqSymm .hyp0)))))
    refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (scalar_vector_dvd _ _ _ _ pos ?_)
    exact (congrAp2 remF z (.eqRefl _)).eqTrans (rem_zero _)
  · have hit := (residue_word_vector_at q F (pw q i) i hi).eqTrans
      ((power_digit q i i hq).eqTrans (eqb_of_eq (.eqRefl _)))
    refine (sum_congr _ _ (.eqRefl _) (monic_eval_term _ _ _ _ _ _ _)).eqTrans ?_
    refine (zero_scalar _ _ _ _ pos).eqTrans ?_
    unfold MonicBasis.basis
    ipra_rw [hit] using [subst_scalarVector]
    exact (monic_unit_action q J r s _ hq hJ hr).eqSymm.eqTrans (monic_power_unit _ _ _ _ _ _ hq hJ hr)

theorem monic_eval_unit (q F R S J r s X : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) :
    Γ ⊢[PRAAx] monicEval q J r s X F (unit (monicPacket q F R S)) ≐ unit (monicPacket q J r s) :=
  (monic_eval_congr _ _ _ _ _ _ (MonicBasis.unit_basis _ _ _ _ hq hF hR)).eqTrans
    ((monic_eval_basis _ _ _ _ _ _ _ hq hJ hr hF).eqTrans (monic_power_zero _ _ _ _ _))

theorem monic_eval_generator (q F R S J r s X i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J)) (hi : Γ ⊢[PRAAx] lt i F) :
    Γ ⊢[PRAAx] monicEval q J r s X F (generatorPower q F R S i) ≐ monicPower q J r s X i :=
  (monic_eval_congr _ _ _ _ _ _ (MonicBasis.generator_power _ _ _ _ _ hq hF hR hi)).eqTrans
    (monic_eval_basis _ _ _ _ _ _ _ hq hJ hr hi)

theorem monic_eval_self (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le two F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] monicEval q F R S (MonicBasis.basis q F one) F A ≐ scalarVector q F one A := by
  refine Prf.eqTrans (fold_congr monicEvalTerm basisSumBody _ _ _ _ _ ?_) (basis_sum q F A hq)
  ipra_enter [hj] with [hq,hF,hR] using [subst_crossData,MonicBasis.subst_basis,pw]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (basis_sum_at _ _ _ _).eqSymm)
  exact scalar_right_congr _ _ _ (MonicBasis.generator_power _ _ _ _ _ hq hF hR hj)

#print axioms monic_eval_basis
#print axioms monic_eval_unit
#print axioms monic_eval_generator
#print axioms monic_eval_self

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
