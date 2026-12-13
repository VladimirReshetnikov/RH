import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationJoin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceCoherence

/-! Use the rectangular minor product directly at each source site. The auxiliary direction factors are absent. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem local_product (T D Z Q b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry T s
    Γ ⊢[PRAAx] inst2 MinorSite.valueBody s (MinorSite.programData (active T D Q b z) D Z) ≐
      minorProd (MinorSource.source t b z) (MinorSource.rightTable T D Z s) (mField t)
        (sField t) (vField t) (count D s) := by
  intro t
  have lay := setup_at T D Q s h hs
  have fit := MinorAxis.fits_of_prefix _ _ _ _ _ _ lay.andE₂ (MinorSite.valid_at D Q s ok hs)
  refine (MinorSite.value_body_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (MinorSite.value_eq_minor_product (MinorSource.source t b z)
    (MinorAxis.eField t) (radix D s) _ _ _ (entry Z s) _ _ _ lay.andE₁ fit)
  have a := (MinorAxis.actions_at (MinorSource.sample T Q b z) D Q s hs).eqTrans
    (MinorSource.action_sample T Q b z s (count D s) hs)
  unfold MinorSite.localValue active
  ipra_rw [a,lay.andE₂] using [MinorSite.subst_value]

theorem coherent_piece (T D Z Q Y G C m N b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (e : Γ ⊢[PRAAx] MinorSource.coherent T D Z Q Y G C m N)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] inst2 MinorSite.valueBody s (MinorSite.programData (active T D Q b z) D Z) ≐
      minorProd (powerSites b z Q N m) Y m (sField (entry T s)) (vField (entry T s)) (count D s) := by
  have a := MinorSource.coherent_at _ _ _ _ _ _ _ _ _ _ e hs
  have c := a.andE₁
  refine (local_product _ _ _ _ _ _ _ h ok hs).eqTrans ?_
  refine Prf.eqTrans ?_ (MinorSource.minor_change _ _ _ _ _ _ _ a.andE₂)
  unfold MinorSource.source
  ipra_rw [c.andE₁,c.andE₂.andE₁,c.andE₂.andE₂.andE₁] using [subst_minorProd,subst_powerSites]

#print axioms local_product
#print axioms coherent_piece

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
