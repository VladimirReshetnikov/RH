import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceNetwork

/-! A substitution can change every right matrix away from the addresses
of this block without changing its determinant product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (minorProd subst_actionData minor_product_at minorAt subst_minorMatrix assignment
  column_det_product_subst)
open GaussianRationalFiniteProduct (product_congr_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def onSites (A B S r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    entry (Syn.shift A) (entry (Syn.shift S) (var 0)) ≐
      entry (Syn.shift B) (entry (Syn.shift S) (var 0)))
ipra_subst onSites [Syn.subst_shift,Syn.shift_subst]

theorem on_sites_at (A B S r j : PTm n) (h : Γ ⊢[PRAAx] onSites A B S r)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry A (entry S j) ≐ entry B (entry S j) := by
  ipra_elim h at j with [hj] using [onSites,subst_entry]

theorem minor_change (X A B m S V r : PTm n) (h : Γ ⊢[PRAAx] onSites A B S r) :
    Γ ⊢[PRAAx] minorProd X A m S V r ≐ minorProd X B m S V r := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [h] using [subst_onSites,subst_actionData]
  refine (minor_product_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (minor_product_at _ _ _ _ _ _ _ _).eqSymm)
  unfold minorAt
  ipra_rw [on_sites_at _ _ _ _ _ h hj] using [subst_minorMatrix,
    GaussianScalarDeterminant.subst_scalarDet]

theorem slots_change (X A B G C m Q N S V r : PTm n)
    (lay : Γ ⊢[PRAAx] slotLayout Q N S V r) (h : Γ ⊢[PRAAx] onSites A B S r) :
    Γ ⊢[PRAAx] slots (assignment X A G C m Q N) N S V r ≐
      slots (assignment X B G C m Q N) N S V r :=
  (column_det_product_subst _ _ _ _ _ _ _ _ _ _ lay).eqTrans
    ((GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (minor_change _ _ _ _ _ _ _ h)).eqTrans
      (column_det_product_subst _ _ _ _ _ _ _ _ _ _ lay).eqSymm)

#print axioms on_sites_at
#print axioms minor_change
#print axioms slots_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
