import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceSplit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceStack

/-! Raw minor products split over consecutive blocks without any scalar normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open MinorAxis (setup subst_setup setup_at sField vField subst_sField subst_vField
  mField qField nField subst_mField subst_qField subst_nField)
open MinorSite (count subst_count diagram radix)
open MinorSource (sites targets width subst_sites subst_targets subst_width active subst_active)
open MinorSubst (minorProd subst_minorProd minor_product_at minorProductBody
  actionData subst_actionData subst_minorAt powerSites subst_powerSites)
open GaussianRationalFiniteProduct (product_split product_congr_bounded offset_at qprod subst_qprod
  product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open MinorSource (join subst_join join_left join_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_minor (X Y m S V U W i j : PTm n)
    (a : Γ ⊢[PRAAx] entry S i ≐ entry U j) (b : Γ ⊢[PRAAx] entry V i ≐ entry W j) :
    Γ ⊢[PRAAx] inst2 minorProductBody i (actionData X Y zero zero m S V) ≐
      inst2 minorProductBody j (actionData X Y zero zero m U W) := by
  refine (minor_product_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_
    (minor_product_at _ _ _ _ _ _ _ _).eqSymm)
  ipra_rw [a,b] using [subst_minorAt]

theorem minors_join (X Y m S V r U W s : PTm n) :
    Γ ⊢[PRAAx] minorProd X Y m (join S r U s) (join V r W s) (r+s) ≐
      qmul (minorProd X Y m S V r) (minorProd X Y m U W s) := by
  refine (product_split minorProductBody _ _ _).eqTrans (qmul_congr ?_ ?_)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_actionData,subst_join]
    exact same_minor _ _ _ _ _ _ _ _ _ (join_left _ _ _ _ _ hi) (join_left _ _ _ _ _ hi)
  · refine product_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hi] using [subst_pairT,subst_actionData,subst_join]
    exact (offset_at _ _ _ _).eqTrans (same_minor _ _ _ _ _ _ _ _ _
      (join_right _ _ _ _ _ hi) (join_right _ _ _ _ _ hi))

def prefixValue (X Y m T D k : PTm n) :=
  minorProd X Y m (sites T D k) (targets T D k) (width D k)
ipra_subst prefixValue

theorem prefix_zero (X Y m T D : PTm n) :
    Γ ⊢[PRAAx] prefixValue X Y m T D zero ≐ GaussianRationalSyntheticDivision.qone := by
  unfold prefixValue
  ipra_rw [MinorSource.width_zero D] using [subst_minorProd]
  exact product_zero _ _

theorem prefix_succ (X Y m T D k : PTm n) :
    Γ ⊢[PRAAx] prefixValue X Y m T D (succ k) ≐ qmul (prefixValue X Y m T D k)
      (minorProd X Y m (sField (entry T k)) (vField (entry T k)) (count D k)) := by
  unfold prefixValue
  ipra_rw [MinorSource.width_succ D k,MinorSource.sites_succ T D k,
    MinorSource.targets_succ T D k] using [subst_minorProd]
  exact minors_join _ _ _ _ _ _ _ _ _

#print axioms same_minor
#print axioms minors_join
#print axioms prefix_zero
#print axioms prefix_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
