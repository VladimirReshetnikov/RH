import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients

/-! Additive cancellation for packed residue jets. Equality of two sums gives
coordinatewise congruence. Adding zero recovers each reduced input code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_vector_at)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem vector_change_left (q F X Y A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] sumVector q F X A ≐ sumVector q F X B) :
    Γ ⊢[PRAAx] sumVector q F Y A ≐ sumVector q F Y B := by
  refine packed_vectors_eq_of_entries F _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hl] with [hq,eq] using [subst_sumVector]
  ipra_scope l sh Δ shifting [q,F,X,A,B]
  have pos := Common.pos_of_one_le hq
  have same := (sum_vector_at q' F' X' A' l hl).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl l)).eqTrans (sum_vector_at q' F' X' B' l hl))
  have residues := rem_of_balanced_add pos (add_comm _ _) (add_comm _ _) (.eqRefl _) same
  exact (sum_vector_at _ _ _ _ _ hl).eqTrans ((rem_add_congr pos (.eqRefl _) residues).eqTrans
    (sum_vector_at _ _ _ _ _ hl).eqSymm)

/-- A common left summand may be replaced even on unreduced input codes. -/
theorem jet_change_left (q F N X Y A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (eq : Γ ⊢[PRAAx] jetAdd q F N X A ≐ jetAdd q F N X B) :
    Γ ⊢[PRAAx] jetAdd q F N Y A ≐ jetAdd q F N Y B := by
  apply sequence_congr_bounded jetAddBody jetAddBody
  ipra_enter [hi] with [hq,eq] using [subst_jetAddData,subst_jetAdd]
  ipra_scope i sh Δ shifting [q,F,N,X,A,B]
  have same := (jet_add_at q' F' N' X' A' i hi).eqSymm.eqTrans
    ((entry_congr eq (.eqRefl i)).eqTrans (jet_add_at q' F' N' X' B' i hi))
  refine (jet_add_body _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact vector_change_left _ _ _ _ _ _ hq same

theorem jet_cancel_left (q F N X A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (rA : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) A ≐ A)
    (rB : Γ ⊢[PRAAx] jetAdd q F N (jetZero q F N) B ≐ B)
    (eq : Γ ⊢[PRAAx] jetAdd q F N X A ≐ jetAdd q F N X B) :
    Γ ⊢[PRAAx] A ≐ B :=
  rA.eqSymm.eqTrans ((jet_change_left q F N X (jetZero q F N) A B hq eq).eqTrans rB)

#print axioms jet_change_left
#print axioms jet_cancel_left

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
