import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceJoin

/-! Products over concatenated slot lists split into the two original
products with the same assignment. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (fillingValue subst_fillingValue evaluateBody evaluate_slot)
open GaussianRationalFiniteProduct (product_split product_congr_bounded offset_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slots (x N S V r : PTm n) := fillingValue x (slotFilling N S V r) r
ipra_subst slots

theorem same_slot (x N S V r U W s i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j s)
    (a : Γ ⊢[PRAAx] entry S i ≐ entry U j) (b : Γ ⊢[PRAAx] entry V i ≐ entry W j) :
    Γ ⊢[PRAAx] inst2 evaluateBody i (pairT x (slotFilling N S V r)) ≐
      inst2 evaluateBody j (pairT x (slotFilling N U W s)) := by
  refine (evaluate_slot _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (evaluate_slot _ _ _ _ _ _ hj).eqSymm)
  ipra_rw [a,b] using [GaussianScalarDeterminant.subst_scalarDet,MinorSubst.subst_evaluation,
    subst_slotMatrix]

theorem slots_join (x N S V r U W s : PTm n) :
    Γ ⊢[PRAAx] slots x N (join S r U s) (join V r W s) (r+s) ≐
      qmul (slots x N S V r) (slots x N U W s) := by
  refine (product_split evaluateBody _ _ _).eqTrans (qmul_congr ?_ ?_)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_slotFilling,subst_join]
    exact same_slot _ _ _ _ _ _ _ _ _ _ (lt_of_lt_of_le hi (le_add_right _ _)) hi
      (join_left _ _ _ _ _ hi) (join_left _ _ _ _ _ hi)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_slotFilling,subst_join]
    exact (offset_at _ _ _ _).eqTrans (same_slot _ _ _ _ _ _ _ _ _ _
      (LeanProofs.IPRA.Foundations.SequenceComposition.add_lt_left _ hi) hi
      (join_right _ _ _ _ _ hi) (join_right _ _ _ _ _ hi))

#print axioms same_slot
#print axioms slots_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
