import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueVectorSumFold

/-! Reassociate residue sums and remove the empty sum in front of a reduced scalar multiple. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueZeroFold (packed_zero_coordinates)
open TerminalJetResidueProducts (zero_coordinates_at)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add_assoc_vec (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (sumVector q F A B) C ≐ sumVector q F A (sumVector q F B C) := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,A,B,C]
  have pos := Common.pos_of_one_le hq
  have ab := rem_eq_of_eq_rem pos (sum_vector_at q' F' A' B' l hl)
  have bc := rem_eq_of_eq_rem pos (sum_vector_at q' F' B' C' l hl)
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact (rem_add_congr pos ab (.eqRefl _)).eqTrans
    ((congrAp2 remF (add_assoc _ _ _) (.eqRefl _)).eqTrans (rem_add_congr pos (.eqRefl _) bc.eqSymm))

theorem add_comm_vec (q F A B : PTm n) :
    Γ ⊢[PRAAx] sumVector q F A B ≐ sumVector q F B A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] using [subst_sumVector]
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans (Prf.eqTrans ?_ (sum_vector_at _ _ _ _ _ hl).eqSymm)
  exact congrAp2 remF (add_comm _ _) (.eqRefl _)

theorem zero_scalar (q F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sumVector q F (digitRows q F zero) (scalarVector q F c A) ≐
      scalarVector q F c A := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq] using [subst_sumVector,subst_digitRows,subst_scalarVector]
  ipra_scope l sh Δ shifting [q,F,c,A]
  have z := zero_coordinates_at _ _ _ (packed_zero_coordinates q' F') hl
  have e := scalar_vector_at q' F' c' A' l hl
  refine (sum_vector_at _ _ _ _ _ hl).eqTrans ?_
  ipra_rw [z,zero_add]
  exact (rem_eq_of_eq_rem (Common.pos_of_one_le hq) e).eqTrans e.eqSymm

#print axioms add_assoc_vec
#print axioms add_comm_vec
#print axioms zero_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
