import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayScaleSum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

/-! Move a scalar through a finite sum of residue vectors. The summand
programs on the two sides can use different input data. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_zero_vec (q F a : PTm n) :
    Γ ⊢[PRAAx] scalarVector q F a (digitRows q F zero) ≐ digitRows q F zero := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_scalarVector,subst_digitRows]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates (Syn.shift q) _) hl
  refine (scalar_vector_at _ _ _ _ _ hl).eqTrans ?_
  exact (congrAp2 remF (mul_eq_zero_of_right z) (.eqRefl _)).eqTrans ((rem_zero _).eqTrans z.eqSymm)

theorem scalar_sum_vec (q F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] scalarVector q F a (sumVector q F A B) ≐
      sumVector q F (scalarVector q F a A) (scalarVector q F a B) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_scalarVector,subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,a,A,B]
  have step := ReplayLinear.scale_sum q' F' a' A' _ B' _ hq
    (scalar_vector_coordinates _ _ _ _) (scalar_vector_coordinates _ _ _ _)
  exact (scalar_vector_at _ _ _ _ _ hl).eqTrans (ReplaySource.scale_entry _ _ _ _ _ _ step hl).eqSymm

theorem fold_scale (f g : PTm 2) (q F a N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      scalarVector (Syn.shift q) (Syn.shift F) (Syn.shift a) (inst2 f (var 0) (Syn.shift x)) ≐
        inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] scalarVector q F a (residueVectorSumFold f q F N x) ≐
      residueVectorSumFold g q F N y := by
  ipra_induct_upto N using [subst_scalarVector,subst_residueVectorSumFold]
  · ipra_rw [residue_vector_sum_fold_zero f,residue_vector_sum_fold_zero g] using [subst_scalarVector]
    exact scalar_zero_vec _ _ _
  · ipra_step [ih,hi] with [hq] using [subst_scalarVector,subst_residueVectorSumFold]
    ipra_rw [residue_vector_sum_fold_succ f,residue_vector_sum_fold_succ g,scalar_sum_vec _ _ _ _ _ hq]
      using [subst_scalarVector]
    exact sum_congr _ _ ih (h.allOpen.wk.wk.impE hi)

#print axioms scalar_zero_vec
#print axioms scalar_sum_vec
#print axioms fold_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
