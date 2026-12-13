import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationLocal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceConstruction

/-! Collect all raw rectangular products on the selected rows of a single right table. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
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

theorem coherent_prefix (T D Z Q Y G C m N b z k : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (e : Γ ⊢[PRAAx] MinorSource.coherent T D Z Q Y G C m N) (hk : Γ ⊢[PRAAx] le k Q) :
    Γ ⊢[PRAAx] qprod MinorSite.valueBody k (MinorSite.programData (active T D Q b z) D Z) ≐
      prefixValue (powerSites b z Q N m) Y m T D k := by
  ipra_induct_upto k using [subst_qprod,MinorSite.subst_programData,subst_active,subst_prefixValue,
    subst_powerSites]
  · exact (product_zero _ _).eqTrans (prefix_zero _ _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [h,ok,e,hk] using [subst_qprod,MinorSite.subst_programData,subst_active,
      subst_prefixValue,subst_powerSites,subst_setup,MinorSite.subst_valid,MinorSource.subst_coherent]
    refine (product_succ _ _ _).eqTrans (Prf.eqTrans ?_ (prefix_succ _ _ _ _ _ _).eqSymm)
    exact qmul_congr ih (coherent_piece _ _ _ _ _ _ _ _ _ _ _ _ h ok e (lt_of_lt_of_le hs hk))

theorem raw_product (T D Z Q G C m N b z : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (addr : Γ ⊢[PRAAx] MinorSource.addressed T D Q G C m N) :
    Γ ⊢[PRAAx] MinorSite.product (active T D Q b z) D Z Q ≐
      minorProd (powerSites b z Q N m) (MinorSource.table T D Z Q) m
        (sites T D Q) (targets T D Q) (width D Q) :=
  coherent_prefix T D Z Q _ G C m N b z Q h ok
    (MinorSource.addressed_coherent T D Z Q G C m N addr) (le_refl _)

#print axioms coherent_prefix
#print axioms raw_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
